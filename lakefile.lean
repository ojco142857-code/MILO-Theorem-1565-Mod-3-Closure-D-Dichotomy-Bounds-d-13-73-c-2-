import Lake
open Lake DSL

package Teorema1565HipotenusaNoCuadrada where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib Teorema1565HipotenusaNoCuadrada where
  roots := #[`Teorema1565HipotenusaNoCuadrada]

lean_lib Teorema1565HipotenusaNoCuadradaVerificado where
  roots := #[`Teorema1565HipotenusaNoCuadradaVerificado]
