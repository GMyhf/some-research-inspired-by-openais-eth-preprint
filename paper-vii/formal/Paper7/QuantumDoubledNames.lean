import Paper7.QuantumDoubledTopology
import Paper7.QuantumEndpointCriterion
import Paper7.AlgebraPermissionExposedCompactRank

/-! The measured doubled graph has ordinary numeric names. Open output
wires are in increasing original wire order, determined by their
computed prefix counts; no abstract finite-type numbering is used. -/
noncomputable section
namespace Paper7.QuantumDoubledNames
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubled
open QuantumEndpointFile QuantumIncidenceBank PermissionExposedCompactRank
open scoped Classical BigOperators
def flag (gs:List (Gate n)) (J:Finset (Fin n)) (j:ℕ):Bool:=if h:j<n then decide (⟨j,h⟩∈free gs J) else false
theorem used (gs:List (Gate n)) (J:Finset (Fin n)) (i:Fin n):
    flag gs J i.val=true ↔ (∃t,active gs t i) ∧ i∉J:=by
  simp only [flag,dif_pos i.isLt,decide_eq_true_eq,free,Finset.mem_sdiff,support_iff]
  apply and_congr_left;intro _
  constructor
  · rintro ⟨t,s,m⟩;exact ⟨t, s,by rw [mark,dif_pos t.isLt];exact m⟩
  · rintro ⟨t,s,on_⟩;have lt:=active_lt gs t i ⟨s,on_⟩
    exact ⟨⟨t,lt⟩,s,by simpa only [mark,dif_pos lt] using on_⟩
def opens (gs:List (Gate n)) (J:Finset (Fin n)):=rank (flag gs J) n
theorem size_ (gs:List (Gate n)) (J:Finset (Fin n)):opens gs J=Fintype.card (OpenWire gs J):=by
  rw [opens,rank,PermissionExposedCountShift.count_sum,Fintype.card_subtype,Finset.card_filter]
  apply Finset.sum_congr rfl;intro i _;by_cases mem:i∈free gs J <;>simp [flag,i.isLt,mem]
def code (gs:List (Gate n)) (J:Finset (Fin n)) (i:OpenWire gs J):Fin (opens gs J):=
  ⟨rank (flag gs J) i.val.val,ordered _ i.val.isLt (by simp [flag,i.val.isLt,i.property])⟩
def openId (gs:List (Gate n)) (J:Finset (Fin n)):OpenWire gs J≃Fin (opens gs J):=
  Equiv.ofBijective (code gs J) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro a b eq;have h:=congrArg Fin.val eq
    change rank (flag gs J) a.val.val=rank (flag gs J) b.val.val at h
    rcases lt_trichotomy a.val.val b.val.val with lt|same|gt
    · exact False.elim ((ordered _ lt (by simp [flag,a.val.isLt,a.property])).ne h)
    · exact Subtype.ext (Fin.ext same)
    · exact False.elim ((ordered _ gt (by simp [flag,b.val.isLt,b.property])).ne h.symm),
    by rw [Fintype.card_fin,size_]⟩)
def layers (A:Type*):(A×Bool)≃A⊕A where
  toFun:=fun p=>if p.2 then .inr p.1 else .inl p.1
  invFun:=fun p=>Sum.elim (fun a=>(a,false)) (fun a=>(a,true)) p
  left_inv:=by rintro ⟨a,s⟩;cases s <;>rfl
  right_inv:=by intro x;cases x <;>rfl
def twice (q:A≃Fin a):(A×Bool)≃Fin (a+a):=((layers A).trans (Equiv.sumCongr q q)).trans finSumFinEquiv
theorem twice_ (q:A≃Fin a) (i:A) (s:Bool):(twice q (i,s)).val=(if s then a else 0)+(q i).val:=by
  cases s with
  | false=>simp [twice,layers]
  | true=>simp [twice,layers];omega
def leftId (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):Vertex gs x z J≃Fin ((list_ gs x z).length+(list_ gs x z).length+opens gs J):=
  (Equiv.sumCongr (twice (Equiv.refl _)) (openId gs J)).trans finSumFinEquiv
def rightId (gs:List (Gate n)) (x z:Basis n):Segment gs x z≃Fin ((list_ gs x z).length+(list_ gs x z).length):=twice (Equiv.refl _)
def edgeId (gs:List (Gate n)) (J:Finset (Fin n)):Edge gs J≃Fin (4*stages gs+4*stages gs+(opens gs J+opens gs J)):=
  (Equiv.sumCongr finSumFinEquiv (twice (openId gs J))).trans finSumFinEquiv
#print axioms openId
end Paper7.QuantumDoubledNames
end
