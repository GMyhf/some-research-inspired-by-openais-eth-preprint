import GeometryCallbackBank

/-! Real unary neutral incidence suffix, without any new dictionary lookup. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open CircuitEncoding.Code

structure NeutralShape where
  L : Nat
  R : Nat
  n : Nat
  pos : 0<n

def NeutralShape.context (a : NeutralShape) := pair (tally a.L) (pair (tally a.R) (tally a.n))

def NeutralShape.row (a : NeutralShape) (j : Nat) : Word :=
  field (a.L+a.n).size (a.L+j) ++ (field (a.R+a.n).size (a.R+j) ++ [false,false])

theorem native_neutral_suffix :
    Computes NeutralShape.context (fun a=>NativeDfsBatch.collected a.row a.n) := by
  let I := Σ a : NeutralShape, Fin a.n
  let src : I → Word := fun z=>pair z.1.context (tally z.2.val)
  let p := copy src
  have lcnt : Prints src (fun z=>tally (z.1.L+z.1.n)) := by
    apply (p.first.first.append p.first.second.second).congr
    intro z
    rw [tally,tally,tally,List.replicate_add]
  have rcnt : Prints src (fun z=>tally (z.1.R+z.1.n)) := by
    apply (p.first.second.first.append p.first.second.second).congr
    intro z
    rw [tally,tally,tally,List.replicate_add]
  have x : Prints src (fun z=>tally (z.1.L+z.2.val)) := by
    apply (p.first.first.append p.second).congr
    intro z
    rw [tally,tally,tally,List.replicate_add]
  have y : Prints src (fun z=>tally (z.1.R+z.2.val)) := by
    apply (p.first.second.first.append p.second).congr
    intro z
    rw [tally,tally,tally,List.replicate_add]
  have cb : Computes src (fun z=>z.1.row z.2.val) := by
    apply (binary_endpoint_row src _ _ _ _ _ _ lcnt rcnt x y).computes
    · intro z
      exact Nat.add_lt_add_left z.2.isLt _
    · intro z
      exact Nat.add_lt_add_left z.2.isLt _
  have loop := collect_rows NeutralShape.context NeutralShape.n NeutralShape.row (fun a=>a.pos) cb
  let copy_ := copy NeutralShape.context
  exact (copy_.both copy_.second.second).computes.then_ loop

#print axioms native_neutral_suffix
end
end SharpETH.Fixed.Producer

