import Paper7.OrdinaryMenuPublicRank
import Paper7.NativePhysicalSlotRanks
import Paper7.MainUniformFilterRank
import Paper7.WordClassPhysicalLists

/-! The named fibre order is exactly the physical prefix-count and select
on an ordinary bit table, including empty fibres. This identifies both
directions of ordinal matching with actual transducers. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.MaskFiles
open NativePhysicalSlots NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open scoped Classical BigOperators
attribute [local irreducible] Prints Computes
open MainUniform.FilterRank

theorem before_rank (m:Fin n→Bool) (j:ℕ):before m j=PermissionExposedCompactRank.rank (extendFlags m) j:=by
  induction j with
  | zero=>simp [before,earlier,PermissionExposedCompactRank.rank,PermissionExposedCountShift.count]
  | succ j ih=>
    rw [PermissionExposedCompactRank.step,←ih,←sum_before,←sum_before]
    by_cases low:j<n
    · let k:Fin n:=⟨j,low⟩
      have one:(∑i:Fin n,if i=k then (m k).toNat else 0)=(m k).toNat:=by simp
      rw [extendFlags,dif_pos low,←show (m k).toNat=(m ⟨j,low⟩).toNat from rfl,←one,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i _
      by_cases same:i=k
      · subst i;cases m k <;>simp [k]
      · have neq:i.val≠j:=fun eq=>same (Fin.ext eq)
        have lt_:i.val<j+1↔i.val<j:=by omega
        simp [lt_,same]
    · rw [extendFlags,dif_neg low];simp only [Bool.toNat_false,Nat.add_zero]
      apply Finset.sum_congr rfl;intro i _
      have l:i.val<j:=lt_of_lt_of_le i.isLt (by omega)
      simp [l,Nat.lt_succ_of_lt l]

theorem count (m:Fin n→Bool):(active m).card=(slots m).length:=
  (entire m).symm.trans ((before_rank m n).trans (rank_counted m))
theorem select_slot (m:Fin n→Bool) (j:Fin (slots m).length):
    select m (Fin.cast (count m).symm j)=physical m j:=by
  symm;apply (hits m _ _).mp
  exact ⟨occupied m j,(before_rank m _).trans (rank_ordinal m j)⟩
theorem slot_rank (m:Fin n→Bool) (i:Fin n) (h:m i=true):before m i.val=(NativePhysicalSlots.ordinal m i h).val:=by
  have e:=rank_ordinal m (NativePhysicalSlots.ordinal m i h);rw [occupied_ordinal] at e
  exact (before_rank m i.val).trans e

variable {α:Type} {s:α→Word} {n:α→ℕ} (m:(a:α)→Fin (n a)→Bool)
  (size_:Num s n) (bank:Prints s (fun a=>List.ofFn (m a)))
include size_ bank
theorem cardinal:Num s (fun a=>(slots (m a)).length):=by
  apply (Capped.totalize (all_prefix s n m n size_.computes size_.computes bank.computes)).congr
  intro a;exact congrArg tally ((entire (m a)).trans (count (m a)))
theorem locate (j:(a:α)→Fin (slots (m a)).length) (number:Num s (fun a=>(j a).val)):
    Num s (fun a=>(physical (m a) (j a)).val):=by
  let i(a:α):Fin (active (m a)).card:=Fin.cast (count (m a)).symm (j a)
  apply (Capped.totalize (select_ s n m i size_.computes number.computes bank.computes)).congr
  intro a;exact congrArg (fun x:Fin (n a)=>tally x.val) (select_slot (m a) (j a))
theorem address (i:(a:α)→Fin (n a)) (yes:∀a,m a (i a)=true) (number:Num s (fun a=>(i a).val)):
    Num s (fun a=>(NativePhysicalSlots.ordinal (m a) (i a) (yes a)).val):=by
  apply (Capped.totalize (all_prefix s n m (fun a=>(i a).val) size_.computes number.computes bank.computes)).congr
  intro a;exact congrArg tally (slot_rank (m a) (i a) (yes a))
end Paper7.OrdinaryMenuPublic.MaskFiles
#print axioms Paper7.OrdinaryMenuPublic.MaskFiles.cardinal
#print axioms Paper7.OrdinaryMenuPublic.MaskFiles.locate
#print axioms Paper7.OrdinaryMenuPublic.MaskFiles.address
