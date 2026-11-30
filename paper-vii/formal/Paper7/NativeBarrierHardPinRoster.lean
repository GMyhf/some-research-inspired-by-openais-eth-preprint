import Paper7.NativeBarrierHardPinRead
import Paper7.CircuitLanguageExplicitVerifier
namespace Paper7.NativeHardPins.Tables
open CircuitEncoding DefinitionalCNF
open scoped BigOperators Classical

theorem wire_mem (v:Wire (Fin w) g):v∈wires w g:=by cases v <;>simp [wires]

theorem copy_mem (F:CNF (Wire (Fin w) g)) (P:Sparse.Ports F) (q:Sparse.Copies P):q∈copiesList P (wires w g):=by
  obtain ⟨u,i⟩:=q;exact List.mem_flatMap.mpr ⟨u,wire_mem u,List.mem_ofFn.mpr ⟨i,rfl⟩⟩
theorem edge_mem (F:CNF (Wire (Fin w) g)) (P:Sparse.Ports F) (e:Sparse.Edge P):e∈edgesList P (wires w g):=by
  obtain ⟨u,i⟩:=e;apply List.mem_flatMap.mpr;refine ⟨u,wire_mem u,?_⟩
  cases i with
  | inl j=>exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  | inr j=>exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

theorem unique_roster [Fintype α] [DecidableEq α] (L:List α) (total:∀x,x∈L) (length_:L.length=Fintype.card α):L.Nodup:=by
  have eq:L.toFinset=Finset.univ:=by ext x;simp [total]
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(L:Multiset α))).mp
  change L.toFinset.card=L.length;rw [eq,length_,Finset.card_univ]

theorem rosters (F:CNF (Wire (Fin w) g)) (P:Sparse.Ports F):
    (copiesList P (wires w g)).Nodup ∧ (edgesList P (wires w g)).Nodup:=
  ⟨unique_roster _ (copy_mem F P) (copy_slots F P),unique_roster _ (edge_mem F P) (edge_slots F P)⟩

namespace Ordinary
open CircuitLanguages CircuitLanguages.Preparation
open ReductionLanguages
theorem original (c:Circuit (Fin w)) (x:Fin w→Bool):
    (NativeNetwork.contraction (network (R:=ℤ) c (fun i=>some (x i)))=1) ↔
      Accepts (ExplicitFile.checker true) (pair (Fields.word (ExplicitFile.word c)) x):=by
  rw [ExplicitFile.exact,pinned];cases c.eval x <;>decide

theorem source_clock: ∃C d,∀w (c:Circuit (Fin w)) (x:Fin w→Bool),
    let input:=pair (Fields.word (ExplicitFile.word c)) x
    let D:=ExplicitFile.checker true
    ∃t≤C*(input.1+1)^d,D.stopped (WordSimulation.MultiTape.run D.machine (D.initial input) t):=by
  obtain ⟨C,d,clock⟩:=ExplicitFile.clock true
  refine ⟨C,d,fun w c x=>?_⟩;obtain ⟨t,cap,h,_⟩:=clock (pair (Fields.word (ExplicitFile.word c)) x);exact ⟨t,cap,h⟩

end Ordinary
end Paper7.NativeHardPins.Tables
#print axioms Paper7.NativeHardPins.Tables.rosters
#print axioms Paper7.NativeHardPins.Tables.Ordinary.source_clock

