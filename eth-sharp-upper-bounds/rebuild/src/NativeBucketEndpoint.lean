import CanonicalLoop
import CanonicalRagged
import Paper7.NativeDfsLeafMaskFile

/-! The endpoint zipper traverses the bucket row masks, not an independently
sorted test-side and variable-side list. An incidence true bit alone consumes
one support-choice bit from the common compact unrank result. -/
namespace SharpETH.Compact.NativeBucket.Width.Endpoint
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeDfsLeaf.MaskFile (choose takeBit)
abbrev W := List Bool

private theorem plen (a b : W) : (pair a b).length=2*a.length+1+b.length :=
  SharpUpper.Canonical.pair_length a b

def point (i j : Nat) : W := pair (tally i) (tally j)

structure Cell where
  row : Nat
  col : Nat
  incidence : Bool
  maskTail : W
  chosen : W

def Cell.src (a : Cell) : W := pair (tally a.row) (pair (tally a.col)
  (pair (a.incidence::a.maskTail) a.chosen))

def Cell.rest (a : Cell) := if a.incidence then a.chosen.tail else a.chosen
def Cell.encoded (a : Cell) := if a.incidence && a.chosen.headD false then
  pair (point a.row a.col) [] else []
def Cell.out (a : Cell) := pair a.rest a.encoded

private theorem headP {A : Type} {s xs : A→W} (p : Prints s xs) :
    Prints s (fun a=>[(xs a).headD false]) := by
  let b := fun a=>(xs a).headD false
  let t := fun a=>(xs a).tail
  have pad : Prints s (fun a=>b a::t a) := by
    apply (p.ifEmpty (constant s [false]) p).congr
    intro a
    cases h : xs a <;> simp [b,t,h]
  exact pad.then_ (takeBit b t)

private theorem tailP {A : Type} {s xs : A→W} (p : Prints s xs) :
    Prints s (fun a=>(xs a).tail) := by
  let b := fun a=>(xs a).headD false
  let t := fun a=>(xs a).tail
  have pad : Prints s (fun a=>b a::t a) := by
    apply (p.ifEmpty (constant s [false]) p).congr
    intro a
    cases h : xs a <;> simp [b,t,h]
  exact pad.then_ (dropOne b t)

theorem cell : Prints Cell.src Cell.out := by
  let p := copy Cell.src
  let bits := p.second.second.second
  let inc := p.second.second.first.then_ (takeBit Cell.incidence Cell.maskTail)
  let spare := choose inc (tailP bits) bits
  let no := constant Cell.src []
  let yes := (p.first.both p.second.first).both no
  have selected := choose inc (choose (headP bits) yes no) no
  exact (spare.both selected).congr (by
    intro a
    cases h:a.incidence <;> simp [Cell.out,Cell.rest,Cell.encoded,point,h])

structure Cursor where
  row : Nat
  col : Nat
  mask : W
  chosen : W
  acc : W

def Cursor.src (s : Cursor) := pair (tally s.row) (pair (tally s.col)
  (pair (pair s.mask s.chosen) s.acc))
def Cursor.site (s : Cursor) : Cell :=
  ⟨s.row,s.col,s.mask.headD false,s.mask.tail,s.chosen⟩
def Cursor.next (s : Cursor) : Cursor :=
  if s.mask.isEmpty then s else
    ⟨s.row,s.col+1,s.mask.tail,s.site.rest,s.acc++s.site.encoded⟩

theorem tick : Prints (fun s : Cursor=>false::s.src) (fun s=>s.mask.isEmpty::s.next.src) := by
  let src := fun s : Cursor=>false::s.src
  let p : Prints src Cursor.src := dropOne (fun _=>false) Cursor.src
  let a := p.second.second.first.first
  let b := p.second.second.first.second
  let A := p.second.second.second
  have stop : Prints src (fun s=>[s.mask.isEmpty]) := by
    apply (a.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    cases s.mask <;> simp
  have args : Prints src (fun s=>s.site.src) := by
    have padded : Prints src (fun s=>s.mask.headD false::s.mask.tail) := by
      apply (a.ifEmpty (constant src [false]) a).congr
      intro s
      cases s.mask <;> simp
    exact p.first.both (p.second.first.both (padded.both b))
  have tag := args.then_ (cell.reindex Cursor.site)
  have nxt := p.first.both (p.second.first.successor.both
    ((tailP a).both tag.first |>.both (A.append tag.second)))
  have word := choose stop p nxt
  apply (stop.append word).congr
  intro s
  cases h:s.mask <;> simp [h,Cursor.next,Cursor.src]

def iterate (s : Cursor) : Nat → Cursor
  | 0 => s
  | j+1 => (iterate s j).next

theorem iterate_mask (s : Cursor) (j : Nat) :
    (iterate s j).mask=s.mask.drop j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (iterate s j).next.mask=_
    unfold Cursor.next
    split
    · rename_i h
      rw [ih]
      have e : s.mask.drop j=[] := List.isEmpty_iff.mp (ih ▸ h)
      rw [e,List.drop_eq_nil_iff.mpr (by have := List.drop_eq_nil_iff.mp e;omega)]
    · rw [ih,List.tail_drop]

private theorem size_row (s : Cursor) (j : Nat) : (iterate s j).row=s.row := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (iterate s j).next.row=s.row
    unfold Cursor.next
    split <;> exact ih

private theorem iterate_bounds (s : Cursor) (j : Nat) :
    (iterate s j).col≤s.col+j ∧ (iterate s j).chosen.length≤s.chosen.length ∧
    (iterate s j).acc.length≤s.acc.length+j*(4*s.row+2*(s.col+j)+3) := by
  induction j with
  | zero => simp [iterate]
  | succ j ih =>
    change (iterate s j).next.col≤_ ∧ (iterate s j).next.chosen.length≤_ ∧
      (iterate s j).next.acc.length≤_
    have sz := size_row s j
    unfold Cursor.next Cell.rest Cell.encoded Cursor.site point
    simp only
    split
    · obtain ⟨a,b,c⟩ := ih
      exact ⟨by omega,b,c.trans (by nlinarith)⟩
    · obtain ⟨a,b,c⟩ := ih
      dsimp only
      refine ⟨by omega,?_,?_⟩
      · split
        · exact (by rw [List.length_tail]; omega : (iterate s j).chosen.tail.length≤s.chosen.length)
        · exact b
      · rw [List.length_append]
        split
        · simp only [plen,tally,List.length_replicate,List.length_nil,sz]
          nlinarith
        · simp only [List.length_nil,Nat.add_zero]
          exact c.trans (by nlinarith)

/-- Recursive specification of one source row: skip false physical slots and
    consume exactly one common choice bit at each true incidence. -/
def oneRow (i j : Nat) : W → W → W × W
  | [], xs => (xs,[])
  | b::ms,xs =>
      let c := Cell.mk i j b ms xs
      let t := oneRow i (j+1) ms c.rest
      (t.1,c.encoded++t.2)

def remaining (s : Cursor) := let t:=oneRow s.row s.col s.mask s.chosen
  pair t.1 (s.acc++t.2)

theorem remaining_step (s : Cursor) : remaining s.next=remaining s := by
  cases h:s.mask with
  | nil => simp [Cursor.next,h]
  | cons b ms =>
    simp [remaining,Cursor.next,Cursor.site,h,oneRow,List.append_assoc]

theorem iterate_remaining (s : Cursor) (j : Nat) : remaining (iterate s j)=remaining s := by
  induction j with
  | zero => rfl
  | succ j ih => exact (remaining_step _).trans ih

open SharpUpper.Canonical.Loop (computes_trajectory)

theorem row : Computes Cursor.src remaining := by
  let N := fun s : Cursor=>s.mask.length+1
  let tr := fun (s : Cursor) j=>(iterate s j).src
  have step : Computes (fun p : Σ s,Fin (N s)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::tr p.1 (p.2.val+1)) := by
    apply (tick.reindex (fun p : Σ s,Fin (N s)=>iterate p.1 p.2.val)).computes.congr
    intro ⟨s,j⟩
    change (iterate s j.val).mask.isEmpty::(iterate s j.val).next.src=_
    rw [show (iterate s j.val).next=iterate s (j.val+1) from rfl]
    congr 1
    rw [iterate_mask,Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq,List.drop_eq_nil_iff]
    have h := j.isLt
    dsimp [N] at *
    omega
  have widths (s : Cursor) : s.row+s.col+s.mask.length+s.chosen.length+s.acc.length+1≤s.src.length+1 := by
    simp only [Cursor.src,plen,tally,List.length_replicate]
    omega
  have limit (s : Cursor) : N s≤s.src.length+1 := by
    have h:=widths s
    dsimp [N];omega
  have fit (s : Cursor) (j : Nat) (h : j≤N s) :
      (tr s j).length≤20*(s.src.length+1)^2 := by
    have z:=widths s
    have jt:=h.trans (limit s)
    have ⟨c,b,A⟩:=iterate_bounds s j
    have w : (iterate s j).mask.length≤s.mask.length := by rw [iterate_mask];simp
    simp only [tr,Cursor.src,plen,tally,List.length_replicate,size_row]
    let q := s.src.length+1
    have c' : (iterate s j).col≤2*q := by dsimp [q];omega
    have a' : (iterate s j).acc.length≤q+q*(8*q+3) := by
      refine A.trans (Nat.add_le_add (by dsimp [q];omega) (Nat.mul_le_mul jt ?_))
      dsimp [q];omega
    have qpos : 1≤q := by dsimp [q];omega
    have w' : s.row+s.mask.length+s.chosen.length≤q := by dsimp [q];omega
    have foldq : q=2*s.row+1+(2*s.col+1+
        (2*(2*s.mask.length+1+s.chosen.length)+1+s.acc.length))+1 := by
      simp only [q,Cursor.src,plen,tally,List.length_replicate]
    rw [←foldq]
    change 2*s.row+1+(2*(iterate s j).col+1+
       (2*(2*(iterate s j).mask.length+1+(iterate s j).chosen.length)+1+(iterate s j).acc.length))≤20*q^2
    nlinarith [Nat.mul_le_mul_left q qpos]
  have execute := computes_trajectory N tr (fun _=>Nat.zero_lt_succ _) (B:=20) (e:=2)
    (by intro s;have e:=limit s; simp only [tr,iterate];nlinarith [Nat.mul_le_mul_left (s.src.length+1) (Nat.le_succ s.src.length)]) fit step
  let end_ := fun s : Cursor=>iterate s (N s)
  let p := copy (fun s : Cursor=>(end_ s).src)
  have finish := p.second.second.first.second.both p.second.second.second
  apply (execute.then_ finish.computes).congr
  intro s
  have z : (end_ s).mask=[] := by
    unfold end_; rw [iterate_mask,List.drop_eq_nil_iff];exact Nat.le_succ _
  rw [←iterate_remaining s (N s)]
  simp [remaining,z,oneRow,end_]

#print axioms row
#print axioms tick
#print axioms cell
end SharpETH.Compact.NativeBucket.Width.Endpoint