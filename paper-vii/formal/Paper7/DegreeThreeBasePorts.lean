import Paper7.DegreeThreeBaseEdges

/-! Every variable or clause vertex belongs to exactly one alternative
edge endpoint. Thus the base spanning ring has only one extra incident
edge per vertex, even though variable choices initially are parallel. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Base
open Equiv

def altPort (p:Fin 6×Bool):Fin 12:=if p.2 then altTarget p.1 else altSource p.1
theorem altPort_injective:Function.Injective altPort:=by decide

open scoped Classical
variable {n m:ℕ}
def extraPort (p:Extra n m×Bool):Vertex n m:=match p.1 with
  | .inl v=>variable_ v (if p.2 then 1 else 0)
  | .inr (c,i)=>clause c (altPort (i,p.2))

theorem extraPort_injective:Function.Injective (@extraPort n m):=by
  rintro ⟨v|⟨c,i⟩,p⟩ ⟨w|⟨d,j⟩,q⟩ h
  · cases p <;>cases q <;>simp [extraPort,variable_] at h
    · subst w;rfl
    · subst w;rfl
  · cases h
  · cases h
  · have eq:=Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
    have same:(i,p)=(j,q):=altPort_injective eq.2
    rcases eq.1 with rfl
    cases same
    rfl

theorem port_source (e:Extra n m):extraPort (e,false)=extraSource e:=by cases e <;>rfl
theorem port_target (e:Extra n m):extraPort (e,true)=extraTarget e:=by cases e <;>rfl

theorem extra_incident_unique (v:Vertex n m) (e f:Extra n m)
    (he:extraSource e=v ∨ extraTarget e=v) (hf:extraSource f=v ∨ extraTarget f=v):e=f:=by
  rw [←port_source e,←port_target e] at he
  rw [←port_source f,←port_target f] at hf
  rcases he with he|he <;>rcases hf with hf|hf <;>
    exact congrArg Prod.fst (extraPort_injective (he.trans hf.symm))

theorem loopless:(graph n m).Loopless:=by
  rintro (v|e) eq
  · change v=next (fun _=>0) v at eq
    have large:1<Fintype.card (Vertex n m):=by simp;omega
    have no:=no_short (next (n:=n) (m:=m) (fun _=>0)) (spanning _) 1 (by decide) large v
    exact no (by simpa only [pow_one] using eq.symm)
  · change extraSource e=extraTarget e at eq
    rw [←port_source e,←port_target e] at eq
    exact (by decide:false≠true) (congrArg Prod.snd (extraPort_injective eq))

end Paper7.DegreeThreeHamiltonian.Base
#print axioms Paper7.DegreeThreeHamiltonian.Base.extra_incident_unique
#print axioms Paper7.DegreeThreeHamiltonian.Base.loopless
