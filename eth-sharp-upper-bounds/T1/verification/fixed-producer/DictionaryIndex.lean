import RaggedRecordReader
import NativeProducerAssembly
import PhysicalWordEquality
import Mathlib.Data.List.Nodup

namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
local instance : BEq Word := instBEqOfDecidableEq

structure RankQuery where
  keys : List Word
  key : Word
  distinct : keys.Nodup
  present : key∈keys

def RankQuery.context (a : RankQuery) := pair (serial a.keys) a.key
def RankQuery.source (a : RankQuery) := pair a.context (tally a.keys.length)

def RankQuery.ret (a : RankQuery) (j : Nat) : Word :=
  if h:j<a.keys.length then
    if a.keys.get ⟨j,h⟩=a.key then tally j else []
  else []

private theorem unique_flat {W : Type} (l : List Nat) (j : Nat) (word : List W)
    (h : j∈l) (hd : l.Nodup) :
    l.flatMap (fun k=>if k=j then word else [])=word := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.nodup_cons] at hd
    by_cases e : x=j
    · subst x
      have hr : l.flatMap (fun k=>if k=j then word else [])=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro y hy
        have neq : y≠j := by intro e; exact hd.1 (e ▸ hy)
        rw [if_neg neq]
      simp [hr]
    · rw [List.flatMap_cons,if_neg e,List.nil_append]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm e)) hd.2

theorem collected_index (a : RankQuery) :
    NativeDfsBatch.collected a.ret a.keys.length = tally (a.keys.idxOf a.key) := by
  let j := a.keys.idxOf a.key
  have hj : j<a.keys.length := List.idxOf_lt_length_iff.mpr a.present
  have he : a.keys.get ⟨j,hj⟩=a.key := List.idxOf_get (a:=a.key) (l:=a.keys) hj
  unfold NativeDfsBatch.collected
  have eq : (List.range a.keys.length).flatMap a.ret =
      (List.range a.keys.length).flatMap (fun k=>if k=j then tally j else []) := by
    apply List.flatMap_congr
    intro k hk
    have hkk := List.mem_range.mp hk
    rw [RankQuery.ret,dif_pos hkk]
    by_cases h : k=j
    · subst k
      rw [if_pos rfl,if_pos he]
    · have hh : a.keys.get ⟨k,hkk⟩ ≠ a.key := by
        intro hg
        have inj := List.get_idxOf a.distinct ⟨k,hkk⟩
        rw [hg] at inj
        exact h inj.symm
      rw [if_neg h,if_neg hh]
  rw [eq]
  exact unique_flat _ j _ (List.mem_range.mpr hj) (List.nodup_range)

private theorem chooseEmpty {I : Type} {s a y z : I → Word}
    (test : Computes s a) (yes : Computes s y) (no : Computes s z) :
    Computes s (fun i=>if (a i).length=0 then y i else z i) := by
  let p := copy (fun i=>pair (a i) (pair (y i) (z i)))
  exact (test.both (yes.both no)).then_ (p.first.ifEmpty p.second.first p.second.second).computes

/-- Physical dictionary lookup of the confirmed existing wire key on a
Nodup namespace. The returned number is the actual ordinal, not the owner
label of the source occurrence. -/
theorem compute_idxOf :
    Computes RankQuery.source (fun a=>tally (a.keys.idxOf a.key)) := by
  have pos (a : RankQuery) : 0<a.keys.length := by
    rcases List.mem_iff_getElem.mp a.present with ⟨i,h,_⟩
    exact (Nat.zero_le i).trans_lt h
  apply (collect_rows RankQuery.context (fun a=>a.keys.length) RankQuery.ret pos ?_).congr collected_index
  let I := Σ a : RankQuery, Fin a.keys.length
  let src : I → Word := fun z=>pair z.1.context (tally z.2.val)
  let p := copy src
  have numeral := (p.first.first.both p.second).computes.then_
    (read_serial.reindex (fun z : I=>⟨z.1.keys,z.2⟩))
  have equal := (numeral.both p.first.second.computes).then_
    (physical_word_equality (fun z : I=>z.1.keys.get z.2) (fun z=>z.1.key)).computes
  apply (chooseEmpty equal (constant src []).computes p.second.computes).congr
  rintro ⟨a,⟨j,hj⟩⟩
  simp only [RankQuery.ret,dif_pos hj]
  by_cases h : a.keys.get ⟨j,hj⟩=a.key <;> simp_all

#print axioms collected_index
#print axioms compute_idxOf
end
end SharpETH.Fixed.Producer

