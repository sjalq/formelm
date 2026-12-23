module FormElm.Kernel.Error exposing (KernelError(..))


type KernelError
    = DuplicateGlobal String
    | UnknownGlobal String
    | UnboundVar Int
    | InvalidUniverseLevel Int
    | ExpectedSort String
    | ExpectedPi String
    | TypeMismatch String
    | QuantityMismatch String
    | ErasedVarUsedInComputational String
    | LinearVarNotUsed String
    | LinearVarUsedMultipleTimes String
    | LinearVarPassedToUnrestricted String
    | LinearUsageMismatchAcrossBranches
    | LinearCapturedInRecursiveMinor
    | LinearRecursiveField String String
    | NonPositiveOccurrence String String
    | NonUniformRecursiveParam String String
    | ConstructorUniverseTooLarge String String
    | LargeEliminationForbidden String
    | InvalidRecursorArity String
    | InvalidDescent String
    | TheoremMustBeProp String
    | OutOfFuel
