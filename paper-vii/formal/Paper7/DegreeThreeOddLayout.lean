import Paper7.NativeValueOrdinaryCounting

/-! The two additional physical witness bits have fixed addresses.
Every old witness and both bits reconstruct the entire new word. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.OddVerifier
open scoped Classical
variable {n:ℕ}

def old (z:Fin (n+2)→Bool):Fin n→Bool:=fun i=>z (i.castAdd 2)
def active (z:Fin (n+2)→Bool):Bool:=z (Fin.natAdd n (0:Fin 2))
def free (z:Fin (n+2)→Bool):Bool:=z (Fin.natAdd n (1:Fin 2))
def assign (a b:Bool) (x:Fin n→Bool):Fin (n+2)→Bool:=Fin.append x ![a,b]

theorem old_assign (a b:Bool) (x:Fin n→Bool):old (assign a b x)=x:=by
  funext i
  exact Fin.append_left x ![a,b] i

theorem active_assign (a b:Bool) (x:Fin n→Bool):active (assign a b x)=a:=by
  change Fin.append x ![a,b] (Fin.natAdd n (0:Fin 2))=a
  rw [Fin.append_right]
  rfl

theorem free_assign (a b:Bool) (x:Fin n→Bool):free (assign a b x)=b:=by
  change Fin.append x ![a,b] (Fin.natAdd n (1:Fin 2))=b
  rw [Fin.append_right]
  rfl

theorem reconstruct (z:Fin (n+2)→Bool):assign (active z) (free z) (old z)=z:=by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    exact Fin.append_left _ _ j
  · intro j
    change Fin.append _ _ (Fin.natAdd n j)= _
    rw [Fin.append_right]
    fin_cases j <;>rfl

theorem words (z:Fin (n+2)→Bool):List.ofFn z=List.ofFn (old z)++[active z,free z]:=by
  have h:=congrArg List.ofFn (reconstruct z)
  rw [assign,List.ofFn_fin_append] at h
  exact h.symm

theorem zero_assign:assign false false (fun _:Fin n=>false)=(fun _=>false):=by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    exact Fin.append_left _ _ j
  · intro j
    change Fin.append _ _ (Fin.natAdd n j)= _
    rw [Fin.append_right]
    fin_cases j <;>rfl

end Paper7.DegreeThreeHamiltonian.OddVerifier
#print axioms Paper7.DegreeThreeHamiltonian.OddVerifier.reconstruct
