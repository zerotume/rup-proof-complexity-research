"""End-to-end checks of tools/logcheck.py with a real Lean compiler on tiny core-Lean fixtures.

Opt-in (needs only the Lean 4.36.0 binary, no Mathlib; a few seconds and well under 1 GiB
per compilation; 14 tests, including genuine wrapped axiom lists and informational output):
    RUP_TEST_LEAN=<path to lean binary> python -B -m unittest tools.tests.test_lean_fixtures -v
(run from the package root), or `python -B tools/tests/test_lean_fixtures.py`.
Each case writes a variant of the fixture control file to a temporary directory, compiles it,
and checks the logcheck verdict.  Without RUP_TEST_LEAN the tests are skipped.
"""
import os, subprocess, sys, tempfile, unittest
from pathlib import Path

TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))
import logcheck  # noqa: E402

LEAN = os.environ.get('RUP_TEST_LEAN')
BASE = '\n'.join([
    '-- fixture control file for the log checker (core Lean only)',   # 1
    'theorem pos_ok : 2 + 2 = 4 := by decide',                        # 2
    '-- neg_a: false arithmetic',                                     # 3
    'theorem neg_a : 2 + 2 = 5 := by decide',                         # 4
    '/-- NEGATIVE `neg_b`: anonymous false comparison. -/',           # 5
    'example : (3 : Nat) = 4 := by',                                  # 6
    '  decide',                                                       # 7
    ''])
SPEC = {'kind': 'negative-controls', 'axiom_reports': [], 'expected_outputs': [], 'negatives': [
    {'name': 'neg_a', 'line': 4, 'col': 32, 'category': 'decide_false', 'proposition': '2 + 2 = 5'},
    {'name': 'neg_b', 'line': 7, 'col': 2, 'category': 'decide_false', 'proposition': '3 = 4'}]}
POS = 'theorem pos_ok : 2 + 2 = 4 := by decide\ntheorem pos_eq : (1 : Nat) = 1 := rfl\n#print axioms pos_ok\n#print axioms pos_eq\n'
SPEC_POS = {'kind': 'positive-controls', 'expected_outputs': ['olean'], 'axiom_reports': ['pos_ok', 'pos_eq']}


@unittest.skipUnless(LEAN, 'set RUP_TEST_LEAN to a Lean 4.36.0 binary')
class RealLean(unittest.TestCase):
    def compile(self, text, spec, name='Fx'):
        with tempfile.TemporaryDirectory() as t:
            src = Path(t) / f'{name}.lean'
            src.write_text(text, encoding='utf-8')
            r = subprocess.run([LEAN, '-o', str(Path(t) / f'{name}.olean'), str(src)], cwd=t,
                               capture_output=True, text=True, timeout=120)
            problems, summ = logcheck.check_module_log(spec, r.stdout + r.stderr, r.returncode, text, src.name)
            return problems, summ, r

    def test_intended_false_decide(self):
        problems, s, _ = self.compile(BASE, SPEC)
        self.assertEqual(problems, []); self.assertEqual(s['negatives_verified'], 2)

    def test_unrelated_unknown_identifier(self):
        problems, _, r = self.compile(BASE.replace('  decide', '  exact missing_name'), SPEC)
        self.assertNotEqual(r.returncode, 0)          # Lean fails, as the old checker required ...
        self.assertTrue(problems, r.stdout)           # ... but this is not the intended rejection

    def test_missing_import(self):
        problems, _, r = self.compile('import NoSuchModule\n' + BASE, SPEC)
        self.assertNotEqual(r.returncode, 0); self.assertTrue(problems, r.stdout)

    def test_syntax_error(self):
        problems, _, r = self.compile(BASE.replace('2 + 2 = 5 := by decide', '2 + 2 = 5 := by decide )'), SPEC)
        self.assertTrue(any('unexpected' in p for p in problems), (problems, r.stdout))

    def test_missing_diagnostic(self):
        problems, _, r = self.compile(BASE.replace('(3 : Nat) = 4', '(3 : Nat) = 3'), SPEC)
        self.assertIn('neg_b: expected rejection diagnostic missing', problems)

    def test_duplicate_diagnostics(self):
        text = BASE.replace('theorem neg_a : 2 + 2 = 5 := by decide',
                            'theorem neg_a : 2 + 2 = 5 ∧ 1 = 2 := ⟨by decide, by decide⟩')
        problems, _, r = self.compile(text, SPEC)
        self.assertTrue(problems, r.stdout)

    def test_unexpected_additional_diagnostic(self):
        problems, _, r = self.compile(BASE + 'theorem extra : (1 : Nat) = 2 := by decide\n', SPEC)
        self.assertTrue(any('unexpected error at 8:' in p for p in problems), (problems, r.stdout))

    def test_positive_controls(self):
        problems, s, r = self.compile(POS, SPEC_POS)
        self.assertEqual(problems, [], r.stdout); self.assertEqual(s['axiom_reports'], 2)

    def test_positive_control_with_sorry(self):
        problems, _, r = self.compile(POS.replace(':= rfl', ':= by sorry'), SPEC_POS)
        self.assertIn("uses 'sorry'", problems)

    def test_positive_control_missing_report(self):
        problems, _, r = self.compile(POS.replace('#print axioms pos_eq\n', ''), SPEC_POS)
        self.assertTrue(any('missing axiom reports' in p for p in problems), problems)

    # ---- v2.0.0-rc2 (re-audit N02, N03)
    def test_genuine_wrapped_axiom_list(self):
        name = 'a_very_long_theorem_name_for_testing_the_wrapping_of_axiom_lists_by_the_formatter_xyz'
        text = f'theorem {name} (p : Prop) : p ∨ ¬p := Classical.em p\n#print axioms {name}\n'
        problems, s, r = self.compile(text, {'kind': 'positive-controls', 'expected_outputs': ['olean'],
                                             'axiom_reports': [name]})
        self.assertIn('[propext,\n', r.stdout)           # Lean really wrapped the list
        self.assertEqual(problems, [], r.stdout)
        self.assertEqual(logcheck.parse_log(r.stdout)['reports'], [(name, ('propext', 'Classical.choice', 'Quot.sound'))])

    def test_genuine_check_output_accepted_when_pinned(self):
        spec = dict(SPEC_POS, expected_check_output=['pos_ok : 2 + 2 = 4'])
        problems, _, r = self.compile(POS + '#check pos_ok\n', spec)
        self.assertEqual(problems, [], r.stdout)
        problems, _, r = self.compile(POS + '#check pos_eq\n', spec)
        self.assertTrue(problems, r.stdout)

    def test_unexpected_eval_output_in_negative_control(self):
        problems, _, r = self.compile(BASE + '#eval "hello"\n', SPEC)
        self.assertIn('"hello"', r.stdout); self.assertTrue(problems, r.stdout)

    def test_output_after_tolerated_warning(self):
        text = 'def f (x : Nat) : Nat := 0\ntheorem t : True := trivial\n#print axioms t\n'
        spec = {'kind': 'library', 'expected_outputs': ['olean'], 'axiom_reports': ['t']}
        _, _, r = self.compile(text, spec)
        warnings = [logcheck.warning_key(d) for d in logcheck.parse_log(r.stdout)['diagnostics'] if d['sev'] == 'warning']
        self.assertEqual(len(warnings), 1, r.stdout)
        self.assertEqual((warnings[0]['line'], warnings[0]['col']), (1, 7))
        self.assertTrue(warnings[0]['message'].startswith('Variable name `x` is not explicitly referenced'))
        spec['expected_warnings'] = warnings
        problems, _, r = self.compile(text, spec)
        self.assertEqual(problems, [], r.stdout)
        # Lean prints the #eval output unprefixed, i.e. as a continuation line of the warning
        problems, _, r = self.compile(text.replace('\ntheorem', '\n#eval "unexpected"\ntheorem'), spec)
        self.assertIn('"unexpected"', r.stdout)
        self.assertTrue(any('unexpected warning at 1:7' in p for p in problems), (problems, r.stdout))


if __name__ == '__main__':
    unittest.main(verbosity=2)
