"""Regression tests for the build harness (audit findings F01, F02, F09, F15; re-audit N02, N03).

No Lean needed:   python -B -m unittest discover -s tools/tests -v
The diagnostic texts below are copied from real Lean 4.36.0 output (see fixtures/README.md);
tools/tests/test_lean_fixtures.py repeats the control cases with a real compiler.
"""
import json, os, subprocess, sys, tempfile, unittest
from pathlib import Path

TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))
import logcheck   # noqa: E402
import build      # noqa: E402
import verify_manifest  # noqa: E402

P = 'E:\\pkg\\lean\\tests\\Ctl.lean'
SRC = '\n'.join([
    'import Foo',                                            # 1
    'namespace N',                                           # 2
    '-- pos_ok: accepted',                                   # 3
    'theorem pos_ok : 2 + 2 = 4 := by decide',               # 4
    '-- neg_a: false arithmetic',                            # 5
    'theorem neg_a : 2 + 2 = 5 := by decide',                # 6
    '/-- NEGATIVE `neg_b`: anonymous control. -/',           # 7
    'example : 3 = 4 := by',                                 # 8
    '  decide',                                              # 9
    'end N', ''])
SPEC_CTL = {'kind': 'negative-controls', 'axiom_reports': [], 'expected_outputs': [], 'negatives': [
    {'name': 'neg_a', 'line': 6, 'col': 32, 'category': 'decide_false', 'proposition': '2 + 2 = 5'},
    {'name': 'neg_b', 'line': 9, 'col': 2, 'category': 'decide_false', 'proposition': '3 = 4'}]}


def dfalse(line, col, prop, path=P):
    return f'{path}:{line}:{col}: error: Tactic `decide` proved that the proposition\n  {prop}\nis false\n'


GOOD_CTL = dfalse(6, 32, '2 + 2 = 5') + dfalse(9, 2, '3 = 4')


def ctl(log, code=1, src=SRC):
    return logcheck.check_module_log(SPEC_CTL, log, code, src, 'Ctl.lean')


class NegativeControls(unittest.TestCase):          # F01
    def test_intended_false_decide_rejections_accepted(self):
        problems, s = ctl(GOOD_CTL)
        self.assertEqual(problems, []); self.assertEqual(s['negatives_verified'], 2)

    def test_unrelated_unknown_identifier_inside_negative(self):
        log = dfalse(6, 32, '2 + 2 = 5') + \
            f'{P}:9:2: error(lean.unknownIdentifier): Unknown identifier `missing_name`\n'
        problems, _ = ctl(log)
        self.assertTrue(any('wrong diagnostic category' in p for p in problems), problems)

    def test_unknown_identifier_elsewhere_in_negative_declaration(self):
        # right declaration, wrong position (e.g. a typo earlier in the statement)
        log = dfalse(6, 32, '2 + 2 = 5') + f'{P}:8:10: error(lean.unknownIdentifier): Unknown identifier `x`\n'
        problems, _ = ctl(log)
        self.assertTrue(any('unexpected error at 8:10' in p for p in problems), problems)
        self.assertTrue(any('neg_b: expected rejection diagnostic missing' in p for p in problems), problems)

    def test_missing_import(self):
        log = (f"{P}:1:0: error: unknown module prefix 'Foo'\n\nNo directory 'Foo' or file 'Foo.olean' "
               "in the search path entries:\nc:\\lean\\lib\\lean\n")
        problems, _ = ctl(log)
        self.assertTrue(any('unexpected error at 1:0' in p for p in problems), problems)
        self.assertEqual(sum('expected rejection diagnostic missing' in p for p in problems), 2)

    def test_syntax_error(self):
        log = GOOD_CTL + f"{P}:6:39: error: unexpected token ')'; expected command\n"
        problems, _ = ctl(log)
        self.assertTrue(any('unexpected error at 6:39' in p for p in problems), problems)

    def test_missing_expected_diagnostic(self):
        problems, _ = ctl(dfalse(6, 32, '2 + 2 = 5'))
        self.assertIn('neg_b: expected rejection diagnostic missing', problems)

    def test_duplicate_diagnostic(self):
        problems, _ = ctl(GOOD_CTL + dfalse(9, 2, '3 = 4'))
        self.assertIn('neg_b: 2 diagnostics, expected exactly one', problems)

    def test_unexpected_additional_diagnostic(self):
        problems, _ = ctl(GOOD_CTL + dfalse(4, 32, '2 + 2 = 4'))
        self.assertTrue(any('unexpected error at 4:32' in p for p in problems), problems)

    def test_wrong_proposition(self):
        problems, _ = ctl(dfalse(6, 32, '2 + 2 = 6') + dfalse(9, 2, '3 = 4'))
        self.assertTrue(any('neg_a: decided proposition differs' in p for p in problems), problems)

    def test_unexpected_warning(self):
        problems, _ = ctl(GOOD_CTL + f'{P}:4:0: warning: unused variable\n')
        self.assertIn('1 unexpected warnings', problems)

    def test_diagnostic_from_other_file(self):
        problems, _ = ctl(GOOD_CTL + "E:\\pkg\\Other.lean:3:0: error: boom\n")
        self.assertTrue(any('other files' in p for p in problems), problems)

    def test_exit_code_alone_is_not_enough(self):
        self.assertTrue(ctl('', code=1)[0])             # no diagnostics at all
        self.assertTrue(ctl('Stack overflow detected. Aborting.\n', code=134)[0])
        self.assertTrue(any('exit code 0' in p for p in ctl(GOOD_CTL, code=0)[0]))

    def test_source_changed_location_moves(self):
        moved = SRC.replace('-- neg_a: false arithmetic\n', '')     # neg_a now on line 5
        problems, _ = ctl(dfalse(5, 32, '2 + 2 = 5') + dfalse(8, 2, '3 = 4'), src=moved)
        self.assertTrue(problems)


SPEC_LIB = {'kind': 'audit', 'expected_outputs': ['olean'], 'axiom_reports': ['N.a', 'N.b', 'N.c']}


def rep(n, ax='propext, Classical.choice, Quot.sound'):
    return f"'{n}' depends on axioms: [{ax}]\n"


def lib(log, code=0, spec=SPEC_LIB):
    return logcheck.check_module_log(spec, log, code, '', 'Lib.lean')[0]


class AxiomReports(unittest.TestCase):              # F02
    def test_complete_reports_accepted(self):
        self.assertEqual(lib(rep('N.a') + rep('N.b') + rep('N.c')), [])

    def test_truncated_log_one_of_three(self):
        self.assertTrue(any('missing axiom reports (2)' in p for p in lib(rep('N.a'))))

    def test_truncated_last_line(self):
        problems = lib(rep('N.a') + rep('N.b') + "'N.c' depends on axioms: [propext, Clas")
        self.assertTrue(any('malformed or truncated' in p for p in problems), problems)

    def test_duplicate_report(self):
        problems = lib(rep('N.a') + rep('N.b') + rep('N.b') + rep('N.c'))
        self.assertTrue(any('duplicate axiom reports' in p for p in problems), problems)

    def test_unexpected_report(self):
        problems = lib(rep('N.a') + rep('N.b') + rep('N.c') + rep('N.d'))
        self.assertTrue(any('unexpected axiom reports' in p for p in problems), problems)

    def test_wrong_association_order(self):
        problems = lib(rep('N.b') + rep('N.a') + rep('N.c'))
        self.assertIn('axiom reports out of the expected order (wrong declaration association)', problems)

    def test_malformed_payload(self):
        problems = lib(rep('N.a') + rep('N.b') + rep('N.c') + 'garbage depends on axioms: [propext]\n')
        self.assertTrue(any('malformed' in p for p in problems), problems)

    def test_forbidden_axiom(self):
        problems = lib(rep('N.a') + rep('N.b', 'propext, sorryAx') + rep('N.c'))
        self.assertTrue(any("non-whitelisted axioms ['sorryAx']" in p for p in problems), problems)
        self.assertIn("uses 'sorry'", problems)

    def test_native_decide_axiom_rejected(self):
        problems = lib(rep('N.a') + rep('N.b', 'propext, Lean.ofReduceBool') + rep('N.c'))
        self.assertTrue(any('Lean.ofReduceBool' in p for p in problems), problems)

    def test_no_axiom_report_permitted_and_counted(self):
        log = rep('N.a') + "'N.b' does not depend on any axioms\n" + rep('N.c')
        problems, s = logcheck.check_module_log(SPEC_LIB, log, 0, '', 'Lib.lean')
        self.assertEqual(problems, []); self.assertEqual(s['no_axiom_reports'], 1)

    def test_no_axiom_report_rejected_if_policy_forbids(self):
        spec = dict(SPEC_LIB, allow_no_axiom_reports=False)
        log = rep('N.a') + "'N.b' does not depend on any axioms\n" + rep('N.c')
        self.assertTrue(lib(log, spec=spec))

    def test_wrapped_axiom_list(self):
        log = rep('N.a') + "'N.b' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n" + rep('N.c')
        self.assertEqual(lib(log), [])

    def test_errors_or_nonzero_exit_in_library(self):
        log = rep('N.a') + rep('N.b') + rep('N.c')
        self.assertTrue(lib(log, code=1))
        self.assertTrue(lib(log + 'E:\\x\\Lib.lean:3:0: error: boom\n'))

    def test_expected_check_output(self):
        spec = dict(SPEC_LIB, expected_check_output=['thm : P'])
        self.assertEqual(lib('thm : P\n' + rep('N.a') + rep('N.b') + rep('N.c'), spec=spec), [])
        self.assertTrue(lib('thm : Q\n' + rep('N.a') + rep('N.b') + rep('N.c'), spec=spec))
        self.assertTrue(lib(rep('N.a') + rep('N.b') + rep('N.c'), spec=spec))

    def test_positive_control_module(self):
        spec = {'kind': 'positive-controls', 'expected_outputs': ['olean'], 'axiom_reports': ['N.pos1']}
        self.assertEqual(lib(rep('N.pos1'), spec=spec), [])
        self.assertTrue(lib(rep('N.pos1') + 'E:\\x\\Lib.lean:2:0: warning: declaration uses \'sorry\'\n', spec=spec))
        self.assertTrue(lib('', spec=spec))


def malformed(problems):
    return any('malformed or truncated axiom report' in p for p in problems)


class StrictAxiomLists(unittest.TestCase):           # re-audit N02 (v2.0.0-rc2)
    def test_single_line_malformed_lists(self):
        for body in [',', ',,', ',,,', ', propext', ',propext', 'propext,', 'propext, ',
                     'propext,, Quot.sound', 'propext, , Quot.sound', 'propext, Quot.sound,',
                     '', ' ', ' propext', 'propext ', 'propext,Quot.sound', 'propext  , Quot.sound',
                     'propext Quot.sound', 'propext; Quot.sound', 'propext, Quot.sound)',
                     '[propext', 'propext, (Quot.sound)', '"propext"', 'propext.', '.propext',
                     'Classical..choice']:
            with self.subTest(body=body):
                problems = lib(rep('N.a') + rep('N.b', body) + rep('N.c'))
                self.assertTrue(malformed(problems), problems)
                self.assertTrue(any('missing axiom reports (1)' in p for p in problems), problems)

    def test_malformed_delimiters(self):
        for line in ["'N.b' depends on axioms: [propext]]", "'N.b' depends on axioms: propext]",
                     "'N.b' depends on axioms: [propext] trailing", "'N.b' depends on axioms: (propext)",
                     "'N.b' depends on axioms: [[propext]]", "'N.b' depends on axioms: [propext",
                     "'N.b' depends on axioms:  [propext]", "'N.b' depends on axioms: [propext] "]:
            with self.subTest(line=line):
                self.assertTrue(malformed(lib(rep('N.a') + line + '\n' + rep('N.c'))))

    def test_malformed_multiline_lists(self):
        for body in ['[propext,\n ,\n Quot.sound]', '[,\n propext]', '[,\n ,\n propext]',
                     '[propext,\n Quot.sound,]', '[propext\n Quot.sound]', '[propext,\nQuot.sound]',
                     '[propext,\n\n Quot.sound]', '[propext,\n Quot.sound]]', '[propext,\n Quot.sound] extra',
                     '[propext,\n Classical.choice,,\n Quot.sound]', '[propext,\n Quot sound]',
                     '[propext,\n ]']:
            with self.subTest(body=body):
                problems = lib(rep('N.a') + f"'N.b' depends on axioms: {body}\n" + rep('N.c'))
                self.assertTrue(problems)
                self.assertTrue(malformed(problems), problems)

    def test_unterminated_multiline_list_at_end_of_log(self):
        problems = lib(rep('N.a') + rep('N.b') + "'N.c' depends on axioms: [propext,\n Classical.choice,")
        self.assertTrue(malformed(problems), problems)

    def test_legitimate_lists_still_accepted(self):
        for log in [rep('N.a') + rep('N.b', 'propext') + rep('N.c', 'Classical.choice, Quot.sound'),
                    # Lean 4.36.0 wraps a long list one element per line, indented by one space
                    rep('N.a') + "'N.b' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n" + rep('N.c'),
                    rep('N.a') + "'N.b' depends on axioms: [propext, Classical.choice,\n Quot.sound]\n" + rep('N.c'),
                    rep('N.a') + "'N.b' does not depend on any axioms\n" + rep('N.c')]:
            with self.subTest(log=log):
                self.assertEqual(lib(log), [])

    def test_grammar_unit(self):
        ok = {'propext': ('propext',), 'propext, Classical.choice, Quot.sound': ('propext', 'Classical.choice', 'Quot.sound'),
              'List.get!': ('List.get!',), '_private.M.0.f': ('_private.M.0.f',), 'A.«b c»': ('A.«b c»',),
              "x'": ("x'",)}
        for body, names in ok.items():
            self.assertEqual(logcheck.parse_axiom_list(body), names)
        for body in ['', ',', 'a,,b', 'a, ', ' a', 'a b', 'a;b', '1a', 'a.']:
            self.assertIsNone(logcheck.parse_axiom_list(body), body)


PL = 'E:\\pkg\\lean\\inherited\\Lib.lean'
WARN = (f'{PL}:8:0: warning: automatically included section variable(s) unused in theorem `N.a`:\n'
        '  [DecidableEq V]\nconsider restructuring your `variable` declarations so that the variables are not in '
        'scope or explicitly omit them:\n  omit [DecidableEq V] in theorem ...\n\n'
        'Note: This linter can be disabled with `set_option linter.unusedSectionVars false`\n')
WARN2 = f'{PL}:31:8: warning: unused variable `h`\n\nNote: This linter can be disabled with `set_option linter.unusedVariables false`\n'


def wkeys(*texts):
    return [logcheck.warning_key(d) for t in texts for d in logcheck.parse_log(t)['diagnostics']]


SPEC_LIBW = dict(SPEC_LIB, expected_warnings=wkeys(WARN, WARN2))
GOOD_LIBW = WARN + WARN2 + rep('N.a') + rep('N.b') + rep('N.c')


class InformationalDiagnostics(unittest.TestCase):    # re-audit N03 (v2.0.0-rc2)
    def test_info_header_rejected_in_every_kind(self):
        info = 'info: unexpected informational output\n'
        self.assertTrue(any('unexpected info diagnostics' in p for p in ctl(GOOD_CTL + f'{P}:1:0: {info}')[0]))
        self.assertTrue(any('unexpected info diagnostics' in p for p in ctl(f'{P}:1:0: {info}' + GOOD_CTL)[0]))
        self.assertTrue(any('unexpected info diagnostics' in p
                            for p in lib(rep('N.a') + rep('N.b') + rep('N.c') + f'{PL}:2:0: {info}')))
        pos = {'kind': 'positive-controls', 'expected_outputs': ['olean'], 'axiom_reports': ['N.pos1']}
        self.assertTrue(any('unexpected info diagnostics' in p for p in lib(rep('N.pos1') + f'{PL}:2:0: {info}', spec=pos)))

    def test_unprefixed_output_in_negative_control(self):
        self.assertTrue(any('unexplained output' in p for p in ctl('"hello"\n' + GOOD_CTL)[0]))
        # after an error, Lean's unprefixed output becomes a continuation line of that diagnostic
        problems = ctl(dfalse(6, 32, '2 + 2 = 5') + '"hello"\n' + dfalse(9, 2, '3 = 4'))[0]
        self.assertTrue(any(p.startswith('neg_a:') for p in problems), problems)

    def test_pinned_warnings_accepted(self):
        self.assertEqual(lib(GOOD_LIBW, spec=SPEC_LIBW), [])

    def test_output_hidden_in_warning_continuation_rejected(self):
        problems = lib(WARN + '"unexpected"\n' + WARN2 + rep('N.a') + rep('N.b') + rep('N.c'), spec=SPEC_LIBW)
        self.assertTrue(any('unexpected warning at 8:0' in p for p in problems), problems)
        problems = lib(WARN + WARN2 + 'thm : P\n' + rep('N.a') + rep('N.b') + rep('N.c'), spec=SPEC_LIBW)
        self.assertTrue(any('unexpected warning at 31:8' in p for p in problems), problems)

    def test_unexpected_missing_changed_or_reordered_warnings(self):
        self.assertTrue(any('unexpected warning at 8:0' in p for p in lib(WARN + rep('N.a') + rep('N.b') + rep('N.c'))))
        self.assertTrue(any('expected warning missing' in p for p in lib(WARN + rep('N.a') + rep('N.b') + rep('N.c'), spec=SPEC_LIBW)))
        self.assertTrue(lib(WARN.replace('8:0', '9:0') + WARN2 + rep('N.a') + rep('N.b') + rep('N.c'), spec=SPEC_LIBW))
        self.assertTrue(lib(WARN.replace('`N.a`', '`N.z`') + WARN2 + rep('N.a') + rep('N.b') + rep('N.c'), spec=SPEC_LIBW))
        self.assertIn('warnings duplicated or out of the expected order',
                      lib(WARN2 + WARN + rep('N.a') + rep('N.b') + rep('N.c'), spec=SPEC_LIBW))
        self.assertIn('warnings duplicated or out of the expected order',
                      lib(WARN + WARN2 + WARN2 + rep('N.a') + rep('N.b') + rep('N.c'), spec=SPEC_LIBW))
        coded = WARN2.replace('warning:', 'warning(lean.unusedVariables):')
        self.assertTrue(lib(WARN + coded + rep('N.a') + rep('N.b') + rep('N.c'), spec=SPEC_LIBW))

    def test_legitimate_informational_output_accepted(self):
        spec = dict(SPEC_LIBW, expected_check_output=['thm : P'])
        self.assertEqual(lib('thm : P\n' + GOOD_LIBW, spec=spec), [])
        self.assertTrue(lib('thm : Q\n' + GOOD_LIBW, spec=spec))


class Selection(unittest.TestCase):                  # F09
    def test_default_selection(self):
        self.assertEqual([m[0] for m in build.select_modules()], build.MODULE_NAMES)
        self.assertEqual(len(build.MODULE_NAMES), 29)

    def test_valid_individual(self):
        self.assertEqual([m[0] for m in build.select_modules('RCores')], ['RCores'])

    def test_unknown(self):
        with self.assertRaises(build.SelectionError):
            build.select_modules('NoSuchModule')

    def test_mixed_valid_and_invalid(self):
        with self.assertRaises(build.SelectionError):
            build.select_modules('RCores,NoSuchModule')

    def test_empty_effective_selection(self):
        with self.assertRaises(build.SelectionError):
            build.select_modules('ControlsBase', skip_tests=True)
        with self.assertRaises(build.SelectionError):
            build.select_modules('')

    def test_duplicates(self):
        with self.assertRaises(build.SelectionError):
            build.select_modules('RCores,RCores')

    def test_command_line(self):
        def cli(*a):
            return subprocess.run([sys.executable, '-B', str(TOOLS / 'build.py'), *a], capture_output=True, text=True)
        r = cli('--plan', '--only', 'NoSuchModule')
        self.assertEqual(r.returncode, 2); self.assertIn('unknown module', r.stderr)
        r = cli('--plan', '--only', 'ControlsBase', '--skip-tests')
        self.assertEqual(r.returncode, 2); self.assertIn('empty', r.stderr)
        r = cli('--plan', '--only', 'RCores')
        self.assertEqual(r.returncode, 0); self.assertEqual(json.loads(r.stdout)['selected_modules'], ['RCores'])
        r = cli('--plan')
        self.assertEqual(r.returncode, 0); self.assertEqual(len(json.loads(r.stdout)['selected_modules']), 29)

    def test_spec_matches_module_table(self):
        spec = build.load_spec()
        self.assertEqual(list(spec['modules']), build.MODULE_NAMES)
        self.assertEqual(spec['totals'], {'library_audit_reports': 108, 'positive_control_reports': 8,
                                          'negative_controls': 26, 'library_audit_expected_warnings': 52})
        self.assertEqual(sum(len(e.get('expected_warnings', [])) for e in spec['modules'].values()), 52)
        self.assertTrue(all(e['kind'] in ('library', 'audit') for e in spec['modules'].values()
                            if 'expected_warnings' in e))
        self.assertEqual(len(spec['modules']['AuditLibrary']['axiom_reports']), 33)
        import hashlib
        for name, sub, *_ in build.MODULES:   # every expectation is bound to the current source
            src = build.LEAN_DIR / sub / f'{name}.lean'
            self.assertEqual(hashlib.sha256(src.read_bytes()).hexdigest(), spec['modules'][name]['source_sha256'], name)


class Manifest(unittest.TestCase):                   # F15
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.d = Path(self.tmp.name)
        (self.d / 'a.txt').write_bytes(b'a'); (self.d / 'sub').mkdir(); (self.d / 'sub/b.txt').write_bytes(b'b')
        import hashlib
        self.h = {k: hashlib.sha256(v).hexdigest() for k, v in {'a.txt': b'a', 'sub/b.txt': b'b'}.items()}

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, lines):
        (self.d / 'SHA256SUMS.txt').write_bytes(''.join(l + '\n' for l in lines).encode())
        return verify_manifest.check(self.d)[1]

    def good(self):
        return [f'{self.h["a.txt"]}  a.txt', f'{self.h["sub/b.txt"]}  sub/b.txt']

    def test_clean(self):
        self.assertEqual(self.write(self.good()), [])

    def test_duplicate(self):
        self.assertTrue(any('duplicate' in p for p in self.write(self.good() + [self.good()[0]])))

    def test_path_escape(self):
        for bad in ['../x.txt', '/etc/passwd', 'C:/x.txt', 'sub\\b.txt', './a.txt', 'sub/../a.txt']:
            probs = self.write(self.good() + [f'{"0" * 64}  {bad}'])
            self.assertTrue(any('unsafe' in p for p in probs), (bad, probs))

    def test_malformed(self):
        self.assertTrue(any('malformed' in p for p in self.write(self.good() + ['xyz  a.txt'])))

    def test_changed_missing_unlisted(self):
        (self.d / 'c.txt').write_bytes(b'c')
        probs = self.write([f'{"0" * 64}  a.txt', f'{self.h["sub/b.txt"]}  sub/b.txt', f'{"0" * 64}  gone.txt'])
        self.assertIn('changed: a.txt', probs); self.assertIn('missing: gone.txt', probs); self.assertIn('unlisted: c.txt', probs)

    def test_generated_dirs_separate(self):
        (self.d / 'build').mkdir(); (self.d / 'build/x.olean').write_bytes(b'x')
        self.assertEqual(self.write(self.good()), [])
        _, probs, gen = verify_manifest.check(self.d, strict=True)
        self.assertEqual(gen, ['build/x.olean']); self.assertTrue(probs)

    def test_crlf_manifest(self):
        (self.d / 'SHA256SUMS.txt').write_bytes(''.join(l + '\r\n' for l in self.good()).encode())
        self.assertTrue(verify_manifest.check(self.d)[1])


class FreshOutput(unittest.TestCase):               # F15
    def test_non_empty_out_refused(self):
        with tempfile.TemporaryDirectory() as t:
            (Path(t) / 'old.txt').write_text('x')
            fake = Path(t) / 'defs'; (fake / 'PEqualNP/Defs').mkdir(parents=True)
            (fake / 'PEqualNP/Defs/SearchRUP.olean').write_bytes(b'')
            r = subprocess.run([sys.executable, '-B', str(TOOLS / 'build.py'), '--defs-lib', str(fake),
                                '--packages', t, '--out', t, '--only', 'RCores'], capture_output=True, text=True)
            self.assertNotEqual(r.returncode, 0); self.assertIn('not empty', r.stderr)

    def test_explicit_lean_version_checked(self):
        with tempfile.TemporaryDirectory() as t:
            fake = Path(t) / 'defs'; (fake / 'PEqualNP/Defs').mkdir(parents=True)
            (fake / 'PEqualNP/Defs/SearchRUP.olean').write_bytes(b'')
            r = subprocess.run([sys.executable, '-B', str(TOOLS / 'build.py'), '--defs-lib', str(fake),
                                '--packages', t, '--out', str(Path(t) / 'out'), '--only', 'RCores',
                                '--lean', sys.executable], capture_output=True, text=True)
            self.assertNotEqual(r.returncode, 0); self.assertIn('expected Lean 4.36.0', r.stderr)


if __name__ == '__main__':
    unittest.main()
