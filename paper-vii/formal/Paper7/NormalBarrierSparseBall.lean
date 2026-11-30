import Paper7.NormalBarrierLearningCost
import Mathlib.Data.List.FinRange

/-! Generate the small Hamming ball by bounded recursion. The actual
test streams its branches and never first enumerates the whole cube. -/

namespace Paper7.NormalBarrier.SparseRecognition
open CapacityPatternsFinite
variable {V : Type*} [DecidableEq V]

def small : List V→ℕ→List (Finset V)
  | [],_=>[∅]
  | _::_,0=>[∅]
  | i::ids,k+1=>small ids (k+1) ++ (small ids k).map (insert i)

theorem small_mem (ids : List V) (k : ℕ) (nd : ids.Nodup) (S : Finset V) :
    S∈small ids k ↔ S⊆ids.toFinset ∧ S.card≤k := by
  induction ids generalizing k S with
  | nil=>simp [small];rintro rfl;simp
  | cons i ids ih=>
    obtain ⟨fresh,tail⟩:=List.nodup_cons.mp nd
    cases k with
    | zero=>simp [small];rintro rfl;simp
    | succ k=>
      simp only [small,List.mem_append,List.mem_map,ih _ tail,List.toFinset_cons]
      constructor
      · rintro (⟨sub,card⟩|⟨T,⟨sub,card⟩,rfl⟩)
        · exact ⟨sub.trans (Finset.subset_insert ..),card⟩
        · exact ⟨Finset.insert_subset_insert i sub,(Finset.card_insert_le ..).trans (Nat.succ_le_succ card)⟩
      · rintro ⟨sub,card⟩
        by_cases present:i∈S
        · right
          refine ⟨S.erase i,⟨?_,?_⟩,Finset.insert_erase present⟩
          · intro j hj
            exact (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hj).2)).resolve_left (Finset.mem_erase.mp hj).1
          · rw [Finset.card_erase_of_mem present];omega
        · left
          refine ⟨?_,card⟩
          intro j hj
          exact (Finset.mem_insert.mp (sub hj)).resolve_left (fun eq=>present (eq ▸ hj))

theorem small_bound (ids : List V) (k : ℕ) : (small ids k).length≤(ids.length+1)^k := by
  induction ids generalizing k with
  | nil=>simp [small]
  | cons i ids ih=>
    cases k with
    | zero=>simp [small]
    | succ k=>
      have a:=ih (k+1)
      have b:=ih k
      have up: (ids.length+1)^k≤(ids.length+2)^k:=Nat.pow_le_pow_left (by omega) k
      simp only [small,List.length_append,List.length_map,List.length_cons]
      rw [pow_succ] at a
      rw [show ids.length+1+1=ids.length+2 by omega,pow_succ]
      nlinarith

structure Scan where
  hit : Bool
  queries : ℕ
  calls : ℕ
  peak : ℕ

def scan (f : Finset V→Bool) : List V→ℕ→Finset V→Scan
  | [],_,base=>⟨f base,1,1,1⟩
  | _::_,0,base=>⟨f base,1,1,1⟩
  | i::ids,k+1,base=>
    let a:=scan f ids (k+1) base
    if a.hit then ⟨true,a.queries,a.calls+1,a.peak+1⟩ else
      let b:=scan f ids k (insert i base)
      ⟨b.hit,a.queries+b.queries,a.calls+b.calls+1,max a.peak b.peak+1⟩

theorem scan_value (f : Finset V→Bool) (ids : List V) (k : ℕ) (base : Finset V) :
    (scan f ids k base).hit=true ↔ ∃S∈small ids k,f (S∪base)=true := by
  induction ids generalizing k base with
  | nil=>simp [scan,small]
  | cons i ids ih=>
    cases k with
    | zero=>simp [scan,small]
    | succ k=>
      by_cases h:(scan f ids (k+1) base).hit=true
      · rw [show (scan f (i::ids) (k+1) base).hit=true by simp [scan,h]]
        simp only [true_iff,small,List.mem_append,List.mem_map]
        obtain ⟨S,hS,yes⟩:=(ih _ _).mp h
        exact ⟨S,Or.inl hS,yes⟩
      · rw [show (scan f (i::ids) (k+1) base).hit=(scan f ids k (insert i base)).hit by simp [scan,h],ih]
        simp only [small,List.mem_append,List.mem_map]
        constructor
        · rintro ⟨S,hs,yes⟩
          refine ⟨insert i S,Or.inr ⟨S,hs,rfl⟩,?_⟩
          simpa only [Finset.insert_union,Finset.union_insert] using yes
        · rintro ⟨S,hs,yes⟩
          rcases hs with hs|⟨T,hT,rfl⟩
          · exact False.elim (h ((ih _ _).mpr ⟨S,hs,yes⟩))
          · exact ⟨T,hT,by simpa only [Finset.insert_union,Finset.union_insert] using yes⟩

theorem scan_queries (f : Finset V→Bool) (ids : List V) (k : ℕ) (base : Finset V) :
    (scan f ids k base).queries≤(small ids k).length := by
  induction ids generalizing k base with
  | nil=>simp [scan,small]
  | cons i ids ih=>
    cases k with
    | zero=>simp [scan,small]
    | succ k=>
      have a:=ih (k+1) base
      have b:=ih k (insert i base)
      simp only [scan,small,List.length_append,List.length_map]
      split_ifs <;> dsimp only <;> omega

theorem scan_calls (f : Finset V→Bool) (ids : List V) (k : ℕ) (base : Finset V) :
    (scan f ids k base).calls≤(ids.length+1)*(small ids k).length := by
  induction ids generalizing k base with
  | nil=>simp [scan,small]
  | cons i ids ih=>
    cases k with
    | zero=>simp [scan,small]
    | succ k=>
      have a:=ih (k+1) base
      have b:=ih k (insert i base)
      have pos:0<(small ids k).length:=by
        have mem:∅∈small ids k:=by
          clear a b ih
          induction ids generalizing k with
          | nil=>simp [small]
          | cons j js h=>cases k <;> simp [small,h]
        exact List.length_pos_of_mem mem
      simp only [scan,small,List.length_append,List.length_map,List.length_cons]
      split_ifs <;> nlinarith

theorem scan_peak (f : Finset V→Bool) (ids : List V) (k : ℕ) (base : Finset V) :
    (scan f ids k base).peak ≤ ids.length+1 := by
  induction ids generalizing k base with
  | nil=>simp [scan]
  | cons i ids ih=>
    cases k with
    | zero=>simp [scan]
    | succ k=>
      have a:=ih (k+1) base
      have b:=ih k (insert i base)
      simp only [scan,List.length_cons]
      split_ifs <;> dsimp only
      · omega
      · exact Nat.succ_le_succ (max_le a b)

def test (t : ℕ) (f : Finset (Fin w)→ZMod 2) (Z O : Finset (Fin w)) : Bool :=
  (scan (fun D=>decide (f (pinned Z O D)≠0)) (List.finRange w)
    (min w (Nat.log 2 t)) ∅).hit

theorem test_eq (t : ℕ) (f : Finset (Fin w)→ZMod 2) (Z O : Finset (Fin w)) :
    test t f Z O=NormalBarrier.test t f Z O := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,scan_value,Finset.union_empty,NormalBarrier.test,List.any_eq_true,
    Finset.mem_toList,mem_informationSet,decide_eq_true_eq,Fintype.card_fin]
  constructor
  · rintro ⟨D,hD,yes⟩
    exact ⟨D,((small_mem _ _ (List.nodup_finRange w) D).mp hD).2,yes⟩
  · rintro ⟨D,hD,yes⟩
    exact ⟨D,(small_mem _ _ (List.nodup_finRange w) D).mpr ⟨by simp,hD⟩,yes⟩

#print axioms small_mem
#print axioms scan_value
#print axioms scan_calls
#print axioms test_eq
end Paper7.NormalBarrier.SparseRecognition
