import NativeSeatCoordinates

namespace Paper7.DiagonalFrontend.ChronologicalSerial
open NativeSeatCoordinates

def records (q : Nat) (F : List (List (Nat×Bool))) : List LiteralRecord :=
  (F.zipIdx q).flatMap (fun (C,i)=>C.map (fun (v,b)=>⟨v,i,b⟩))

def serial : List (List α) → Nat → Nat → Nat
  | [], _, u => u
  | _::_, 0, u => u
  | c::cs, k+1,u => c.length+serial cs k u

theorem exact (q : Nat) (F : List (List (Nat×Bool))) (k u : Nat)
    (C : List (Nat×Bool)) (a : Nat) (s : Bool)
    (hc : F[k]?=some C) (hu : C[u]?=some (a,s)) :
    (records q F)[serial F k u]?=some ⟨a,q+k,s⟩ := by
  induction F generalizing q k with
  | nil=>simp at hc
  | cons c cs ih=>
    cases k with
    | zero=>
      simp at hc
      subst C
      have in_ := (List.getElem?_eq_some_iff.mp hu).1
      unfold records
      simp only [serial,List.zipIdx_cons,List.flatMap_cons,Nat.add_zero]
      rw [List.getElem?_append_left (by simpa using in_),List.getElem?_map,hu]
      rfl
    | succ k=>
      have rest := ih (q+1) k (by simpa using hc)
      unfold records
      simp only [serial,List.zipIdx_cons,List.flatMap_cons]
      rw [List.getElem?_append_right (by simp)]
      simp only [List.length_map,Nat.add_sub_cancel_left]
      simpa only [Nat.add_right_comm q 1 k] using rest

theorem canonical (F : List (List (Nat×Bool))) (k u : Nat)
    (C : List (Nat×Bool)) (a : Nat) (s : Bool)
    (hc : F[k]?=some C) (hu : C[u]?=some (a,s)) :
    (oldRecords F)[serial F k u]?=some ⟨a,k,s⟩ := by
  simpa [records,oldRecords] using exact 0 F k u C a s hc hu

#print axioms canonical
end Paper7.DiagonalFrontend.ChronologicalSerial
