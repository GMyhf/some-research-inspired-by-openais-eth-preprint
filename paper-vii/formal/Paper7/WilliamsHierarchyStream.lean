import Paper7.WilliamsHierarchyParts

namespace Paper7.WilliamsHierarchy
open WordSimulation.MultiTape NativeDfsControl.Files
def clip (bits:ℕ→Bool) (i n:ℕ):Word:=List.ofFn (fun j:Fin n=>bits (i+j.val))
theorem clip_length (bits:ℕ→Bool) (i n:ℕ):(clip bits i n).length=n:=List.length_ofFn
theorem clip_add (bits:ℕ→Bool) (i n m:ℕ):clip bits i (n+m)=clip bits i n++clip bits (i+n) m:=by
  apply List.ext_getElem
  · simp only [clip_length,List.length_append]
  · intro j _ _;by_cases h:j<n
    · rw [List.getElem_append_left (by rwa [clip_length])];simp only [clip,List.getElem_ofFn]
    · rw [List.getElem_append_right (by rw [clip_length];omega)]
      simp only [clip,List.getElem_ofFn,List.length_ofFn];congr 1;omega
theorem clip_take (bits:ℕ→Bool) (i n j:ℕ) (le:j≤n):(clip bits i n).take j=clip bits i j:=by
  rw [show n=j+(n-j) by omega,clip_add,List.take_left' (clip_length ..)]
theorem clip_one (bits:ℕ→Bool) (i:ℕ):clip bits i 1=[bits i]:=by simp [clip,List.ofFn_succ]
namespace Device
def stream (A:Device q k) (s:Config q k 2) (b:ℕ→Bool) (i t:ℕ):=A.travel s (clip b i t)
theorem stream_add (A:Device q k) (s:Config q k 2) (b:ℕ→Bool) (i t u:ℕ):
    A.stream s b i (t+u)=A.stream (A.stream s b i t) b (i+t) u:=by unfold stream;rw [clip_add,A.append]
theorem shift (L:Device q k) (R:Device r k) (c d:Fin r→Bool) (s:Config q k 2) (b:ℕ→Bool) (i t:ℕ)
    (h:(L.table false).table[code (read (L.stream s b i t))]=none):∃j≤t,
    (L.sequential R c).stream (Sequential.leftState d s) b i (j+1)=
      Sequential.rightState (L.stream s b i t).register (Sequential.transfer c (L.stream s b i t)):=by
  obtain ⟨j,le,hit,live⟩:=L.firstStop s (clip b i t) h
  rw [clip_length] at le;rw [clip_take _ _ _ _ le] at live hit
  refine ⟨j,le,?_⟩;unfold stream;rw [clip_add,clip_one,append,left _ _ _ _ _ _ live,hit]
  exact L.switch R c d _ _ ((L.sync _ _).mpr h)
theorem deterministicShift (M:Machine q k 2) (R:Device r k) (c d:Fin r→Bool) (s:Config q k 2)
    (t:ℕ) (stopped:M.table[code (read (run M s t))]=none):∃j≤t,∀b:ℕ→Bool,∀i:ℕ,
    ((fixed M).sequential R c).stream (Sequential.leftState d s) b i (j+1)=
      Sequential.rightState (run M s t).register (Sequential.transfer c (run M s t)):=by
  classical
  let P:=fun j:ℕ=>M.table[code (read (run M s j))]=none
  have found:∃j,P j:=⟨t,stopped⟩;let j:=Nat.find found;have early:P j:=Nat.find_spec found
  have le:j≤t:=Nat.find_min' found stopped
  have hit:run M s t=run M s j:=by
    rw [show t=j+(t-j) by omega,ReductionLanguages.run_add,Sequential.halted_run M _ early]
  refine ⟨j,le,?_⟩;intro b i
  have live (f:Fin (clip b i j).length):((fixed M).table (clip b i j)[f.val]).table[code (read ((fixed M).travel s ((clip b i j).take f.val)))]≠none:=by
    have lt_:f.val<j:=by simpa only [clip_length] using f.isLt
    rw [deterministic,List.length_take,Nat.min_eq_left f.isLt.le];exact Nat.find_min found lt_
  unfold stream;rw [clip_add,clip_one,append,left _ _ _ _ _ _ live,deterministic,clip_length,hit]
  exact (fixed M).switch R c d _ _ early
end Device
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.Device.deterministicShift
#print axioms Paper7.WilliamsHierarchy.Device.shift
