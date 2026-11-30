import Paper7.AlgebraPermissionBondPrice

/-! A network over a dyadic word ring reduces bond by bond to its
prime-field network, including its internal contractions. -/
namespace Paper7.PermissionBondReduction
open Finset CopyCuts PermissionBalancedFour PermissionBalancedCut PermissionBondPrice

variable {R F X Y:Type} [CommSemiring R] [CommSemiring F]
def castNet (φ:R→+*F)(A:Net X Y R):Net X Y F where
  ports:=A.ports
  dimension:=A.dimension
  leftStates:=A.leftStates
  rightStates:=A.rightStates
  leftBlocks:=A.leftBlocks
  rightBlocks:=A.rightBlocks
  left p x q i:=φ (A.left p x q i)
  right p y q i:=φ (A.right p y q i)

theorem commutes (φ:R→+*F)(A:Net X Y R)(x:X)(y:Y):
    contract (castNet φ A) x y=φ (contract A x y):=by
  simp [contract,castNet,map_sum,map_mul,map_prod,Key]

variable {N K:ℕ}(C:Fin N×Fin N→Bool)(root:Fin N)(copy:Fin K)
theorem modular {U:Type}[Fintype U](P:ℕ)(hp:0<P)(bal:Balanced C)(large:2≤N)(t:Target)
    (nets:U→Net (Side C false) (Side C true) (ZMod (2^P)))
    (ok:∀x y,∑u,contract (nets u) x y=(value root copy (fill C x y) t:ZMod (2^P))):
    2^quota N≤∑u,capacity (nets u):=by
  have dvd:2∣2^P:=dvd_pow_self 2 (Nat.ne_of_gt hp)
  let φ:=ZMod.castHom dvd (ZMod 2)
  have h:=price C root copy bal large t (fun u=>castNet φ (nets u)) (fun x y=>by
    simp only [commutes,←map_sum,ok, map_natCast])
  exact h

#print axioms commutes
#print axioms modular
end Paper7.PermissionBondReduction
