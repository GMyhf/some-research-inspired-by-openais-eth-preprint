import Paper7.BackdoorPhysicalLeafIndex
import Paper7.AlgebraPermissionModulusFold
import Mathlib.Data.List.Induction

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource
open Explicit Explicit.Scan CircuitLanguages.Relativized RankReduction RankReduction.Physical.GateQueries
open scoped BigOperators

def valueAt (B z:Support n) (a b i:ℕ):Bool:=
  if memAt B i then memAt z i else light a b (CompactRank.count (memAt Bᶜ) i)

theorem value_at (B z:Support n) (a b:ℕ) (i:Fin n):
    valueAt B z a b i.val=Tape.bit (merge B z (point Bᶜ.card a b) i):=by
  by_cases in_:i∈B
  · have fixed:i∉Bᶜ:=by simpa using in_
    rw [valueAt,mem_at,decide_eq_true in_,if_pos rfl,mem_at,merge,dif_neg fixed]
    by_cases one:i∈z <;>simp [one,Tape.bit]
  · have h:i∈Bᶜ:=Finset.mem_compl.mpr in_
    rw [valueAt,mem_at,decide_eq_false in_,if_neg Bool.false_ne_true,merge,dif_pos h,original_rank Bᶜ i h]
    exact (bit_gate _).symm

def termBit (L:Input n r) (B z:Support n) (a b u:ℕ):Bool:=
  (List.range n).all (fun i=>!(Data.incidence L u i) || valueAt B z a b i)
theorem term_iff (L:Input n r) (B z:Support n) (a b u:ℕ):
    termBit L B z a b u=true ↔ ∀i:Fin n,Data.incidence L u i.val=true → valueAt B z a b i.val=true:=by
  rw [termBit,List.all_eq_true];constructor
  · intro all_ i set_;have z:=all_ i.val (List.mem_range.mpr i.isLt);rwa [set_,Bool.not_true,Bool.false_or] at z
  · intro all_ i hi;let j:Fin n:=⟨i,List.mem_range.mp hi⟩
    cases bit_:Data.incidence L u i with
    | false=>rfl
    | true=>simpa only [Bool.not_true,Bool.false_or] using all_ j bit_

theorem term_value (L:Input n r) (B z:Support n) (a b:ℕ) (u:Fin (occurrences L).length):
    let x:=merge B z (point Bᶜ.card a b)
    termBit L B z a b u.val=Tape.bit (∏i∈(occurrences L)[u.val].2,x i):=by
  let x:=merge B z (point Bᶜ.card a b);let U:=(occurrences L)[u.val].2
  have test:(∀i:Fin n,Data.incidence L u.val i.val=true → valueAt B z a b i.val=true) ↔ U⊆ones x:=by
    constructor
    · intro h i hi;apply (mem_ones ..).mpr;have on_:=h i (by rw [Data.at_,decide_eq_true_eq];exact hi)
      rw [value_at] at on_;exact of_decide_eq_true on_
    · intro h i hi;rw [Data.at_,decide_eq_true_eq] at hi
      rw [value_at,Tape.bit,decide_eq_true_eq];exact (mem_ones ..).mp (h hi)
  apply Bool.eq_iff_iff.mpr;rw [term_iff,test,product_indicator]
  by_cases ok:U⊆ones x <;>simp [ok,U,x,Tape.bit] at *

def event (row:Fin r) (x:X n) (q:Fin r×Support n):F:=if q.1=row then ∏i∈q.2,x i else 0
def eventBit (L:Input n r) (B z:Support n) (row:Fin r) (a b u:ℕ):Bool:=Original.owner L u row.val && termBit L B z a b u

theorem event_value (L:Input n r) (B z:Support n) (row:Fin r) (a b:ℕ) (u:Fin (occurrences L).length):
    eventBit L B z row a b u.val=Tape.bit (event row (merge B z (point Bᶜ.card a b)) (occurrences L)[u.val]):=by
  let q:=(occurrences L)[u.val];have own:Original.owner L u.val row.val=decide (q.1=row):=by
    simp only [Original.owner,List.getElem?_eq_getElem u.isLt,Option.any_some];exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];exact ⟨Fin.ext,congrArg Fin.val⟩)
  have val:=term_value L B z a b u
  change ((Original.owner L u.val row.val) && termBit L B z a b u.val)=Tape.bit (if q.1=row then _ else 0)
  rw [own];by_cases h:q.1=row
  · rw [decide_eq_true h,Bool.true_and,if_pos h];exact val
  · rw [decide_eq_false h,Bool.false_and,if_neg h];decide

theorem event_sum (L:Input n r) (row:Fin r) (x:X n):
    ((occurrences L).map (event row x)).sum=sparseEval (L row) x:=by
  let cells:=fun i:Fin r=>(L i).map (fun U=>(i,U))
  let term:=fun i:Fin r=>if i=row then sparseEval (L i) x else 0
  have line (i:Fin r):((cells i).map (event row x)).sum=term i:=by
    by_cases eq:i=row
    · simp [cells,term,List.map_map,Function.comp_def,event,eq,sparseEval]
    · simp [cells,term,List.map_map,Function.comp_def,event,eq]
  have groups (ks:List (Fin r)):((ks.flatMap cells).map (event row x)).sum=(ks.map term).sum:=by
    induction ks with
    | nil=>rfl
    | cons i ks ih=>rw [List.flatMap_cons,List.map_append,List.sum_append,line,ih,List.map_cons,List.sum_cons]
  change (((List.finRange r).flatMap cells).map (event row x)).sum=_
  rw [groups,←List.ofFn_eq_map,List.sum_ofFn];simp [term]

theorem read_xor (xs:List α) (f:α→F) (bits:ℕ→Bool) (values:∀i:Fin xs.length,bits i.val=Tape.bit (f xs[i.val])):
    PermissionModulusFold.fold Bool.xor false bits xs.length=Tape.bit ((xs.map f).sum):=by
  induction xs using List.reverseRecOn with
  | nil=>rfl
  | append_singleton xs x ih=>
    have small (i:Fin xs.length):bits i.val=Tape.bit (f xs[i.val]):=by
      have h:=values ⟨i.val,by simp;omega⟩;simpa only [List.getElem_append_left i.isLt] using h
    have last:=values ⟨xs.length,by simp⟩
    simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] at last
    rw [List.length_append,List.length_singleton,PermissionModulusFold.fold,ih small,last,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Tape.bit_add]

def sampleBit (L:Input n r) (B z:Support n) (row:Fin r) (a b:ℕ):Bool:=
  PermissionModulusFold.fold Bool.xor false (eventBit L B z row a b) (occurrences L).length
theorem sample_value (L:Input n r) (B z:Support n) (row:Fin r) (a b:ℕ):
    sampleBit L B z row a b=Tape.bit (sparseEval (L row) (merge B z (point Bᶜ.card a b))):=by
  rw [sampleBit,read_xor (occurrences L) (event row (merge B z (point Bᶜ.card a b))) _ (event_value L B z row a b),event_sum]

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.sample_value
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.event_value
