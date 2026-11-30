import Std

/-! Arithmetic for the actual reserved diagonal page directory. It uses
the gadget's chronological occurrence order (0,1,2,3), not the order
of the two Boolean endpoint fields. -/
namespace Paper7.DiagonalFrontend.NativeSeatCoordinates

def portOffset (var side : Bool) : Nat :=
  if var then (if side then 2 else 3) else (if side then 1 else 0)
def localVar (o : Nat) : Bool := decide (2≤o)
def localEnd (o : Nat) : Bool := decide (o=1 ∨ o=2)
def auxPort (h v : Nat) (end_ : Bool) : Nat :=
  h+4*(v/2)+portOffset (decide (v%2=1)) end_
def pageNumber (position : Nat) (rowSide : Bool) := 2*position+rowSide.toNat

theorem offset_bound (v b : Bool) : portOffset v b<4 := by cases v <;> cases b <;> decide
theorem local_inverse (v b : Bool) :
    localVar (portOffset v b)=v ∧ localEnd (portOffset v b)=b := by cases v <;> cases b <;> decide

theorem aux_port_bound (h g v : Nat) (hv : v<2*g) (b : Bool) :
    auxPort h v b<h+4*g := by
  have bound := offset_bound (decide (v%2=1)) b
  unfold auxPort
  omega

theorem aux_inverse (h v : Nat) (b : Bool) :
    let a := auxPort h v b-h
    2*(a/4)+(localVar (a%4)).toNat=v ∧ localEnd (a%4)=b := by
  let bit := decide (v%2=1)
  let t := portOffset bit b
  have ht : t<4 := offset_bound _ _
  have val : auxPort h v b-h=4*(v/2)+t := by simp [auxPort, bit, t]; omega
  have div : (4*(v/2)+t)/4=v/2 := by omega
  have mod : (4*(v/2)+t)%4=t := by omega
  change 2*((auxPort h v b-h)/4)+(localVar ((auxPort h v b-h)%4)).toNat=v ∧
    localEnd ((auxPort h v b-h)%4)=b
  rw [val,div,mod,(local_inverse bit b).1,(local_inverse bit b).2]
  have hm := Nat.mod_lt v (by decide : 0<2)
  by_cases h : v%2=1
  · simp [bit,h]; omega
  · simp [bit,h]; omega

theorem aux_injective (h a v : Nat) (b c : Bool)
    (same : auxPort h a b=auxPort h v c) : a=v ∧ b=c := by
  have aa := aux_inverse h a b
  have vv := aux_inverse h v c
  dsimp only at aa vv
  rw [same] at aa
  exact ⟨aa.1.symm.trans vv.1,aa.2.symm.trans vv.2⟩

theorem page_injective (a b : Nat) (r s : Bool) (h : pageNumber a r=pageNumber b s) :
    a=b ∧ r=s := by
  cases r <;> cases s <;> simp [pageNumber] at h ⊢ <;> omega

def active (h k p : Nat) (side : Bool) : Bool :=
  if p<h then true else
    let r := p-h
    !side && decide (2*(r/4)+(localVar (r%4)).toNat<h*k)

theorem active_old (h k p : Nat) (inside : p<h) (side : Bool) :
    active h k p side=true := by simp [active, inside]
theorem active_aux (h k v : Nat) (b side : Bool) :
    active h k (auxPort h v b) side=(!side && decide (v<h*k)) := by
  have inv := (aux_inverse h v b).1
  have hn : ¬auxPort h v b<h := by unfold auxPort; omega
  simp only [active,if_neg hn,inv]

#print axioms aux_port_bound
#print axioms aux_inverse
#print axioms aux_injective
#print axioms page_injective
#print axioms active_old
#print axioms active_aux
end Paper7.DiagonalFrontend.NativeSeatCoordinates

namespace Paper7.DiagonalFrontend.NativeSeatCoordinates

structure LiteralRecord where
  variableId : Nat
  clauseId : Nat
  positive : Bool
  deriving Repr, DecidableEq

def oldRecords (F : List (List (Nat×Bool))) : List LiteralRecord :=
  F.zipIdx.flatMap (fun (C,i) => C.map (fun (v,b)=>⟨v,i,b⟩))

/-- The appended gadget clause order is ¬z; z∨¬w; ¬w. -/
def fourRecords (n c i : Nat) : List LiteralRecord :=
    [⟨n+2*i,c+3*i,false⟩,⟨n+2*i,c+3*i+1,true⟩,
     ⟨n+2*i+1,c+3*i+1,false⟩,⟨n+2*i+1,c+3*i+2,false⟩]

def augmentedRecords (F : List (List (Nat×Bool))) (n g : Nat) : List LiteralRecord :=
  oldRecords F ++ (List.range g).flatMap (fourRecords n F.length)

theorem augmented_len (F : List (List (Nat×Bool))) (n g : Nat) :
    (augmentedRecords F n g).length=(oldRecords F).length+4*g := by
  have h : ∀xs : List Nat,(xs.flatMap (fourRecords n F.length)).length=4*xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 4+4*xs.length=4*(xs.length+1)
      omega
  unfold augmentedRecords
  rw [List.length_append,h,List.length_range]

/-- Reserved packet file, in the actual chronological occurrence order.
Each row has both physical ports; the Boolean marks whether its slot-0
page is rotated. The caller must supply the genuine parsed core F. -/
def reserved (F : List (List (Nat×Bool))) (n k : Nat) :
    List (LiteralRecord × Bool × Bool) :=
  let h := (oldRecords F).length
  let g := (h*k+1)/2
  (augmentedRecords F n g).zipIdx.flatMap (fun (r,j)=>
    [(r,false,active h k j false),(r,true,active h k j true)])

theorem reserved_len (F : List (List (Nat×Bool))) (n k : Nat) :
    (reserved F n k).length=2*((oldRecords F).length+4*(((oldRecords F).length*k+1)/2)) := by
  have h : ∀xs : List (LiteralRecord×Nat),
      (xs.flatMap (fun (r,j)=>[(r,false,active (oldRecords F).length k j false),
                            (r,true,active (oldRecords F).length k j true)])).length=2*xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨r,j⟩:=a
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  unfold reserved
  rw [h,List.length_zipIdx,augmented_len]

#print axioms augmented_len
#print axioms reserved_len
end Paper7.DiagonalFrontend.NativeSeatCoordinates

namespace Paper7.DiagonalFrontend.NativeSeatCoordinates

def segmentLeft (h k edge t : Nat) : Nat × Bool :=
  if t=0 then (edge,false) else (auxPort h (edge*k+(t-1)) true,false)
def segmentRight (h k edge t : Nat) : Nat × Bool :=
  if t=k then (edge,true) else (auxPort h (edge*k+t) false,false)

theorem low_ordinal {h k edge t : Nat} (he : edge<h) (ht : t<k) :
    edge*k+t<h*k := by
  have rect := Nat.mul_le_mul_right k (show edge+1≤h by omega)
  rw [Nat.add_mul,Nat.one_mul] at rect
  omega

theorem segment_active (h k edge t : Nat) (he : edge<h) (ht : t≤k) :
    active h k (segmentLeft h k edge t).1 (segmentLeft h k edge t).2 = true ∧
    active h k (segmentRight h k edge t).1 (segmentRight h k edge t).2 = true := by
  constructor
  · by_cases z:t=0
    · simpa [segmentLeft,z] using active_old h k edge he false
    · have small : edge*k+(t-1)<h*k:=low_ordinal he (by omega)
      simp [segmentLeft,z,active_aux,small]
  · by_cases last_:t=k
    · simpa [segmentRight,last_] using active_old h k edge he true
    · have small : edge*k+t<h*k:=low_ordinal he (by omega)
      simp [segmentRight,last_,active_aux,small]

theorem segment_distinct (h k edge t : Nat) (he : edge<h) :
    segmentLeft h k edge t ≠ segmentRight h k edge t := by
  intro equal
  by_cases z:t=0 <;> by_cases last_:t=k
  · simp only [segmentLeft,segmentRight,if_pos z,if_pos last_] at equal
    have impossible := congrArg Prod.snd equal
    cases impossible
  · have hl : h≤auxPort h (edge*k+t) false := by unfold auxPort; omega
    have same := congrArg Prod.fst equal
    simp only [segmentLeft,segmentRight,if_pos z,if_neg last_] at same
    omega
  · simp only [segmentLeft,segmentRight,if_neg z,if_pos last_] at equal
    have impossible := congrArg Prod.snd equal
    cases impossible
  · have e := congrArg Prod.fst equal
    simp only [segmentLeft,segmentRight,if_neg z,if_neg last_] at e
    have contra := (aux_injective _ _ _ _ _ e).2
    cases contra

#print axioms segment_active
#print axioms segment_distinct
end Paper7.DiagonalFrontend.NativeSeatCoordinates
