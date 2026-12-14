import Lake
open Lake DSL
package AHComplete where
  leanOptions := #[⟨`autoImplicit, false⟩]
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"
lean_lib OAI
lean_lib Literature where
  roots := #[`DistinctMultiplicativeAmple, `DistinctMultiplicativeContact, `DistinctMultiplicativeDegree, `DistinctMultiplicativeExistence, `DistinctMultiplicativeFibre, `DistinctMultiplicativeGlobal, `DistinctMultiplicativeJets, `DistinctMultiplicativePersistent, `DistinctMultiplicativeRigidity, `DistinctMultiplicativeStatement, `OAI017Review, `OAIApproximationAdapter, `OAIFormalLogAdapter, `RationalLogAnalytic, `RationalLogArithmeticAssembly, `RationalLogAsymptotic, `RationalLogGeometryParameters, `RationalLogMain, `RationalLogMatrixBridge, `RationalLogParameters, `Round2MainReference, `SupportCore, `MuBLog, `RidoutLog, `RidoutPadic, `ArtinHasse]
@[default_target]
lean_lib Proof
