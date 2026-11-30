import Paper7.WilliamsHierarchyControl

namespace Paper7.WilliamsHierarchy.Device
open WordSimulation.MultiTape Placement NativeDfsControl.Files
def place (L:Layout k K) (A:Device q k):Device q K where
  table b:=machine L (Layout.refl 2) (A.table b)
  together i:=by
    change ((Vector.ofFn _)[i.val]:Option _).isSome=((Vector.ofFn _)[i.val]:Option _).isSome
    rw [Vector.getElem_ofFn,Vector.getElem_ofFn]
    simp only [Option.isSome_map];exact A.together _
theorem traveled (L:Layout k K) (A:Device q k) (bg:Config q K 2) (s:Config q k 2) (v:Word):
    (place L A).travel (fill L (Layout.refl 2) bg s) v=fill L (Layout.refl 2) bg (A.travel s v):=by
  induction v generalizing s with|nil=>rfl|cons b v ih=>
    change (place L A).travel (step (machine _ _ _) (fill _ _ _ _)) v=_;rw [step_fill,ih];rfl
theorem fill_stop (L:Layout k K) (A:Device q k) (bg:Config q K 2) (s:Config q k 2) (b:Bool):
    ((place L A).table b).table[code (read (fill L (Layout.refl 2) bg s))]=none ↔ (A.table b).table[code (read s)]=none:=by
  rw [show (place L A).table b=machine L (Layout.refl 2) (A.table b) from rfl,stopped_exact,restrict_fill]
theorem sync (A:Device q k) (s:Config q k 2) (b:Bool):(A.table b).table[code (read s)]=none ↔ (A.table false).table[code (read s)]=none:=by
  cases b with|false=>rfl|true=>
    have e:=A.together (code (read s));cases l:(A.table false).table[code (read s)] <;>cases r:(A.table true).table[code (read s)] <;>simp_all
theorem firstStop (A:Device q k) (s:Config q k 2) (v:Word) (h:(A.table false).table[code (read (A.travel s v))]=none):
    ∃j≤v.length,A.travel s (v.take j)=A.travel s v ∧
      ∀i:Fin (v.take j).length,(A.table (v.take j)[i.val]).table[code (read (A.travel s ((v.take j).take i.val)))]≠none:=by
  classical
  let P:=fun j:ℕ=>(A.table false).table[code (read (A.travel s (v.take j)))]=none
  have found:∃j,P j:=⟨v.length,by simpa only [P,List.take_length] using h⟩
  let j:=Nat.find found
  have end_:P j:=Nat.find_spec found
  have le_:j≤v.length:=Nat.find_min' found (by simpa only [P,List.take_length] using h)
  have hit:A.travel s v=A.travel s (v.take j):=by
    conv_lhs=>rw [←List.take_append_drop j v,A.append,A.stationary _ end_]
  refine ⟨j,le_,hit.symm,?_⟩;intro i active
  have lt_:i.val<j:=i.isLt.trans_le (by simp [List.length_take])
  have gone:=((A.sync _ _).mp active);rw [List.take_take,Nat.min_eq_left lt_.le] at gone
  exact Nat.find_min found lt_ gone

theorem left_time (L:Device q k) (R:Device r k) (c d:Fin r→Bool) (s:Config q k 2) (v:Word) (b:Bool)
    (h:(L.table false).table[code (read (L.travel s v))]=none):∃j≤v.length,
    (L.sequential R c).travel (Sequential.leftState d s) (v.take j++[b])=
      Sequential.rightState (L.travel s v).register (Sequential.transfer c (L.travel s v)):=by
  obtain ⟨j,hj,hit,live⟩:=L.firstStop s v h
  refine ⟨j,hj,?_⟩;rw [append,left _ _ _ _ _ _ live,hit]
  exact L.switch R c d _ b ((L.sync _ b).mpr h)
end Paper7.WilliamsHierarchy.Device
#print axioms Paper7.WilliamsHierarchy.Device.left_time
#print axioms Paper7.WilliamsHierarchy.Device.traveled
