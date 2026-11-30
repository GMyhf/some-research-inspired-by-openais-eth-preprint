import Paper7.AlgebraPermissionExposedCountShift

/-! Compact the actual occurring declaration identifiers in their
original increasing order. Their rank is the counted prefix of the
physically computed used flags, including gaps between used names. -/
namespace Paper7.PermissionExposedCompactRank
open DefinitionalCNF CNFCloning PermissionExposedUsed PermissionExposedCountShift
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable

def rank (b:ℕ→Bool) (i:ℕ):=PermissionExposedCountShift.count b i
theorem step (b:ℕ→Bool) (i:ℕ):rank b (i+1)=rank b i+(b i).toNat:=rfl
theorem mono (b:ℕ→Bool):Monotone (rank b):=monotone_nat_of_le_succ (fun i=>by rw [step];omega)
theorem ordered (b:ℕ→Bool) {i j:ℕ} (ij:i<j) (active:b i=true):rank b i<rank b j:=by
  have one:rank b (i+1)=rank b i+1:=by rw [step,active];rfl
  exact (by omega:rank b i<rank b (i+1)).trans_le (mono b ij)

def live {n:ℕ} (F:CNF (Fin n)) (i:ℕ):Bool:=!(unused F i)
theorem yes {n:ℕ} (F:CNF (Fin n)) (v:Fin n):live F v.val=true ↔ v∈Set.range (owner F):=by
  by_cases seen:v∈Set.range (owner F) <;> simp [live,unused,v.isLt,seen]
theorem size {n:ℕ} (F:CNF (Fin n)):rank (live F) n=Fintype.card (Used F):=by
  rw [rank,count_sum,Fintype.card_subtype,Finset.card_filter]
  apply Finset.sum_congr rfl;intro i _
  by_cases seen:i∈Set.range (owner F) <;> simp [live,unused,i.isLt,seen]

def label {n:ℕ} (F:CNF (Fin n)) (a:Used F):Fin (rank (live F) n):=
  ⟨rank (live F) a.val.val,ordered _ a.val.isLt ((yes F a.val).mpr a.property)⟩
theorem injective {n:ℕ} (F:CNF (Fin n)):Function.Injective (label F):=by
  intro a b eq
  have re:rank (live F) a.val.val=rank (live F) b.val.val:=congrArg Fin.val eq
  rcases lt_trichotomy a.val.val b.val.val with lo|same|hi
  · exact False.elim ((ordered _ lo ((yes F _).mpr a.property)).ne re)
  · exact Subtype.ext (Fin.ext same)
  · exact False.elim ((ordered _ hi ((yes F _).mpr b.property)).ne re.symm)
noncomputable def ids {n:ℕ} (F:CNF (Fin n)):Used F≃Fin (Fintype.card (Used F)):=
  (Equiv.ofBijective (label F) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective F,(size F).symm.trans (Fintype.card_fin _).symm⟩)).trans (finCongr (size F))
theorem address {n:ℕ} (F:CNF (Fin n)) (e:Position F):
    (ids F (tag F e)).val=rank (live F) (owner F e).val:=rfl

#print axioms size
#print axioms address
end Paper7.PermissionExposedCompactRank
