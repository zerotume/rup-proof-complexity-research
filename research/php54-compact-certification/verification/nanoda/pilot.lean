theorem auditPilot : True := True.intro
theorem auditNoFalse : False → False := fun h => h
theorem auditArithmetic : 2 + 2 = 4 := rfl
