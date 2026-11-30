import Std

/-! Executable vacant-page component of the §30.14 query. Coordinate zero
is the least significant base-64 digit (as in finFunctionFinEquiv); the
serialized integer fields themselves are most-significant-bit first. -/
namespace Paper7.DiagonalFrontend.VacantSeats

structure Page where
  row : Nat
  col : Nat
  copy : Nat
  deriving Repr, DecidableEq
structure Address where
  page : Page
  slot : Nat
  deriving Repr, DecidableEq

def flip (p : Page) : Page :=
  ⟨64*(p.row/64)+p.col%64,64*(p.col/64)+p.row%64,p.copy⟩

theorem flip_involution (p : Page) : flip (flip p)=p := by
  rcases p with ⟨x,y,c⟩
  rw [Page.mk.injEq]
  dsimp [flip]
  omega

theorem flip_in_extent (p : Page) (N : Nat) (r : p.row<64*N) (c : p.col<64*N) :
    (flip p).row<64*N ∧ (flip p).col<64*N := by
  rcases p with ⟨x,y,j⟩
  simp only [flip] at *
  omega

def vacant (occupied : Nat) (p : Page) : Prop :=
  ¬(p.row=0 ∧ p.col=0 ∧ p.copy<occupied)
instance (n : Nat) (p : Page) : Decidable (vacant n p) :=
  inferInstanceAs (Decidable (¬(p.row=0 ∧ p.col=0 ∧ p.copy<n)))

theorem flip_zero (p : Page) :
    (flip p).row=0 ∧ (flip p).col=0 ↔ p.row=0 ∧ p.col=0 := by
  rcases p with ⟨x,y,c⟩
  simp only [flip]
  omega

theorem flip_vacant (n : Nat) (p : Page) : vacant n (flip p) ↔ vacant n p := by
  unfold vacant
  have same := flip_zero p
  change ¬((flip p).row=0 ∧ (flip p).col=0 ∧ p.copy<n) ↔ _
  omega

def evenAddress (p : Page) (j i : Nat) : Address := ⟨p,4*j+2*i⟩
def oddAddress (p : Page) (j i : Nat) : Address := ⟨flip p,4*j+2*i+1⟩

def recover (a : Address) : Page × Nat × Nat × Bool :=
  let side := decide (a.slot%2=1)
  ((if side then flip a.page else a.page),a.slot/4,(a.slot%4)/2,side)

theorem even_roundtrip (p : Page) (j i : Nat) (hi : i<2) :
    recover (evenAddress p j i)=(p,j,i,false) := by
  have h1 : (4*j+2*i)%2 ≠ 1 := by omega
  have h2 : (4*j+2*i)/4=j := by omega
  have h3 : ((4*j+2*i)%4)/2=i := by omega
  simp only [recover,evenAddress,h1,h2,h3,decide_false,Bool.false_eq_true,if_false]

theorem odd_roundtrip (p : Page) (j i : Nat) (hi : i<2) :
    recover (oddAddress p j i)=(p,j,i,true) := by
  have h1 : (4*j+2*i+1)%2=1 := by omega
  have h2 : (4*j+2*i+1)/4=j := by omega
  have h3 : ((4*j+2*i+1)%4)/2=i := by omega
  simp only [recover,oddAddress,h1,h2,h3,if_true,decide_true,flip_involution]

theorem even_odd_distinct (p q : Page) (j i j' i' : Nat) :
    evenAddress p j i ≠ oddAddress q j' i' := by
  intro eq
  have s := congrArg Address.slot eq
  change 4*j+2*i=4*j'+2*i'+1 at s
  omega

theorem same_column_zero_digit (p : Page) (j i : Nat) :
    (oddAddress p j i).page.row%64=(evenAddress p j i).page.col%64 := by
  change (64*(p.row/64)+p.col%64)%64=p.col%64
  omega

def pages (width copies occupied : Nat) : List Page :=
  (List.range width).flatMap (fun c=>(List.range width).flatMap (fun r=>
    (List.range copies).filterMap (fun k=>
      let p : Page := ⟨r,c,k⟩
      if vacant occupied p then some p else none)))

def vacantWires (width copies occupied segments : Nat) : List (Address×Address) :=
  (pages width copies occupied).flatMap (fun p=>
    (List.range segments).flatMap (fun j=>
      [(evenAddress p j 0,oddAddress p j 0),(evenAddress p j 1,oddAddress p j 1)]))

def addressMSB (width value : Nat) : List Bool :=
  List.ofFn (fun j : Fin width=>value.testBit (width-1-j.val))

def rowBytes (leftW rightW left right : Nat) (y x : Bool) : List Bool :=
  addressMSB leftW left ++ addressMSB rightW right ++ [y,x]

theorem width_exact (leftW rightW left right : Nat) (y x : Bool) :
    (rowBytes leftW rightW left right y x).length=leftW+rightW+2 := by
  simp [rowBytes,addressMSB,List.length_append,Nat.add_assoc]

def densePage (width copies : Nat) (p : Page) :=
  (p.col*width+p.row)*copies+p.copy

def denseAddress (width copies slots : Nat) (a : Address) :=
  densePage width copies a.page*slots+a.slot

#print axioms flip_involution
#print axioms flip_in_extent
#print axioms flip_vacant
#print axioms even_roundtrip
#print axioms odd_roundtrip
#print axioms even_odd_distinct
#print axioms same_column_zero_digit
#print axioms width_exact

end Paper7.DiagonalFrontend.VacantSeats

namespace Paper7.DiagonalFrontend.VacantSeats

def rebuild (r : Page × Nat × Nat × Bool) : Address :=
  if r.2.2.2 then oddAddress r.1 r.2.1 r.2.2.1 else evenAddress r.1 r.2.1 r.2.2.1

/-- The two endpoint lists not only avoid collisions: each slot of a
vacant page has a unique inverse witness, including short widths. -/
theorem rebuild_recover (a : Address) : rebuild (recover a)=a := by
  obtain ⟨p,s⟩:=a
  by_cases parity : s%2=1
  · have eq : 4*(s/4)+2*(s%4/2)+1=s := by omega
    simp only [recover,rebuild,parity,decide_true,if_true,oddAddress,flip_involution,eq]
  · have eq : 4*(s/4)+2*(s%4/2)=s := by omega
    simp only [recover,rebuild,parity,decide_false,Bool.false_eq_true,if_false,evenAddress,eq]

theorem recover_is_vacant (a : Address) (old : Nat) (h : vacant old a.page) :
    vacant old (recover a).1 := by
  simp only [recover]
  split
  · exact (flip_vacant old a.page).mpr h
  · exact h

theorem recover_fits (a : Address) (s : Nat) (h : a.slot<4*s) :
    (recover a).2.1<s ∧ (recover a).2.2.1<2 := by
  change a.slot/4<s ∧ (a.slot%4)/2<2
  omega

def rowBlock (leftW rightW : Nat) (rows : List (Nat×Nat×Bool×Bool)) : List Bool :=
  rows.flatMap (fun (l,r,y,x)=>rowBytes leftW rightW l r y x)

theorem block_length (leftW rightW : Nat) (rows : List (Nat×Nat×Bool×Bool)) :
    (rowBlock leftW rightW rows).length=rows.length*(leftW+rightW+2) := by
  induction rows with
  | nil=>simp [rowBlock]
  | cons r rs ih=>
    obtain ⟨l,r,y,x⟩:=r
    simp only [rowBlock,List.flatMap_cons,List.length_cons,List.length_append,width_exact,Nat.succ_mul]
    change (leftW+rightW+2)+(rowBlock leftW rightW rs).length=rs.length*(leftW+rightW+2)+(leftW+rightW+2)
    rw [ih,Nat.add_comm]

#print axioms rebuild_recover
#print axioms recover_is_vacant
#print axioms recover_fits
#print axioms block_length
end Paper7.DiagonalFrontend.VacantSeats

namespace Paper7.DiagonalFrontend.VacantSeats

def rot (slots : Nat) (active : Bool) (s : Nat) : Nat :=
  if active then if s+1=slots then 0 else s+1 else s
def unrot (slots : Nat) (active : Bool) (s : Nat) : Nat :=
  if active then if s=0 then slots-1 else s-1 else s
theorem rot_fit {slots s : Nat} (h : s<slots) (active : Bool) :
    rot slots active s<slots := by
  unfold rot
  split <;> (try split) <;> omega
theorem unrot_rot {slots s : Nat} (_h : s<slots) (active : Bool) :
    unrot slots active (rot slots active s)=s := by
  cases active
  · rfl
  · simp only [rot,unrot,if_true]
    split <;> split <;> omega
theorem rot_unrot {slots s : Nat} (_h : s<slots) (active : Bool) :
    rot slots active (unrot slots active s)=s := by
  cases active
  · rfl
  · simp only [rot,unrot,if_true]
    split <;> split <;> omega

def classifyReserved (slots : Nat) (active : Bool) (s : Nat) : Nat × Nat × Bool :=
  let z := unrot slots active s
  if z=0 then (0,0,false) else if z+1=slots then (1,0,false)
  else (2,(z-1)/2,decide ((z-1)%2=1))

theorem hard_tag (slots : Nat) (h : 1<slots) (active : Bool) :
    classifyReserved slots active (rot slots active 0)=(0,0,false) := by
  rw [classifyReserved,unrot_rot (by omega)]
  rfl
theorem bridge_tag (slots : Nat) (h : 1<slots) (active : Bool) :
    classifyReserved slots active (rot slots active (slots-1))=(1,0,false) := by
  rw [classifyReserved,unrot_rot (by omega)]
  rw [if_neg (by omega),if_pos (by omega)]
theorem filler_tag (slots j : Nat) (side active : Bool)
    (h : 2*j+2<slots-1) :
    classifyReserved slots active (rot slots active (2*j+1+side.toNat))=(2,j,side) := by
  rw [classifyReserved,unrot_rot (by cases side <;> simp <;> omega)]
  have nz : 2*j+1+side.toNat≠0 := by omega
  have last_ : 2*j+1+side.toNat+1≠slots := by
    cases side <;> simp <;> omega
  rw [if_neg nz,if_neg last_]
  cases side <;> simp <;> omega

#print axioms rot_fit
#print axioms unrot_rot
#print axioms rot_unrot
#print axioms hard_tag
#print axioms bridge_tag
#print axioms filler_tag
end Paper7.DiagonalFrontend.VacantSeats

namespace Paper7.DiagonalFrontend.VacantSeats

/-- Materialize the vacant subsection using the same dense column-first
address order. The per-endpoint flags are an explicit argument of the
row schema, not supplied proof that the entire §30.14 query consumes
these bytes. -/
def vacantBlock (labelWidth copies occupied segments addrW : Nat)
    (flags : Address×Address→Bool×Bool) : List Bool :=
  let total := 4*segments
  rowBlock addrW addrW ((vacantWires labelWidth copies occupied segments).map
    (fun e=>(denseAddress labelWidth copies total e.1,
      denseAddress labelWidth copies total e.2,(flags e).1,(flags e).2)))

theorem vacant_block_length (labelWidth copies occupied segments addrW : Nat)
    (flags : Address×Address→Bool×Bool) :
    (vacantBlock labelWidth copies occupied segments addrW flags).length=
      (vacantWires labelWidth copies occupied segments).length*(addrW+addrW+2) := by
  unfold vacantBlock
  rw [block_length,List.length_map]

example : flip ⟨65,130,7⟩=⟨66,129,7⟩ := by decide
example : rowBytes 4 3 9 2 false true = [true,false,false,true,false,true,false,false,true] := by decide
set_option maxRecDepth 3000 in
example : (vacantBlock 2 2 1 1 5 (fun _=>(false,true))).length=168 := by decide

#print axioms vacant_block_length
end Paper7.DiagonalFrontend.VacantSeats
