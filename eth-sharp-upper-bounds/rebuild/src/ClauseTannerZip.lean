import RetainedFrameRun
import Paper7.NativeDfsLeafMaskFile

namespace SharpETH.GeneralSender.TannerZip
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (choose takeBit)
open SharpUpper.Canonical.Loop (computes_trajectory)

structure Scan where
  left : Word
  right : Word
  acc : Word

def Scan.file (s : Scan) := pair s.left (pair s.right s.acc)
def Scan.src (s : Scan) := false::s.file

def step (f : Bool → Bool → Bool) (s : Scan) : Scan :=
  if s.left.isEmpty then s else
    ⟨s.left.tail,s.right.tail,s.acc++[f (s.left.headD false) (s.right.headD false)]⟩

private theorem safeHead {α : Type} {src raw : α→Word} (p : Prints src raw) :
    Prints src (fun x=>(raw x).headD false::(raw x).tail) := by
  apply (p.ifEmpty (constant src [false]) p).congr
  intro a
  cases raw a <;> rfl

theorem tick (f : Bool→Bool→Bool) :
    Computes Scan.src (fun s : Scan=>s.left.isEmpty::(step f s).file) := by
  let raw : Prints Scan.src (fun s=>pair s.left (pair s.right s.acc)) :=
    dropOne (fun _ : Scan=>false) Scan.file
  have L := safeHead raw.first
  have R := safeHead raw.second.first
  have lh := L.then_ (takeBit (fun s : Scan=>s.left.headD false) (fun s : Scan=>s.left.tail))
  have rh := R.then_ (takeBit (fun s : Scan=>s.right.headD false) (fun s : Scan=>s.right.tail))
  have paired := choose lh (choose rh (constant _ [f true true]) (constant _ [f true false]))
    (choose rh (constant _ [f false true]) (constant _ [f false false]))
  have bit : Prints Scan.src (fun s=>[f (s.left.headD false) (s.right.headD false)]) := by
    apply paired.congr
    intro s
    cases s.left.headD false <;> cases s.right.headD false <;> simp
  have LT := L.then_ (dropOne (fun s : Scan=>s.left.headD false) (fun s : Scan=>s.left.tail))
  have RT := R.then_ (dropOne (fun s : Scan=>s.right.headD false) (fun s : Scan=>s.right.tail))
  have go := LT.both (RT.both (raw.second.second.append bit))
  have flag : Prints Scan.src (fun s=>[s.left.isEmpty]) := by
    apply (raw.first.ifEmpty (constant _ [true]) (constant _ [false])).congr
    intro s
    cases s.left <;> rfl
  have updated : Prints Scan.src (fun s=>(step f s).file) := by
    apply (raw.first.ifEmpty raw go).congr
    intro s
    cases h:s.left <;> simp [step,Scan.file,h]
  exact (flag.append updated).computes

def after (f : Bool→Bool→Bool) (s : Scan) : Nat → Scan
  | 0 => s
  | i+1 => step f (after f s i)

theorem after_sizes (f : Bool→Bool→Bool) (s : Scan) (eq : s.left.length=s.right.length) (i : Nat) :
    (after f s i).left.length=s.left.length-i ∧ (after f s i).right.length=s.right.length-i ∧
      (after f s i).acc.length≤s.acc.length+i := by
  induction i with
  | zero => simp [after]
  | succ i ih =>
    obtain ⟨L,R,A⟩ := ih
    let q := after f s i
    change (step f q).left.length=_ ∧ (step f q).right.length=_ ∧ (step f q).acc.length≤_
    change q.left.length=_ at L
    change q.right.length=_ at R
    change q.acc.length≤_ at A
    cases h:q.left with
    | nil =>
      have stepEq : step f q=q := by simp [step,h]
      rw [stepEq,h]
      simp only [h,List.length_nil] at L
      simp only [List.length_nil]
      omega
    | cons b bs =>
      have stepEq : step f q=⟨bs,q.right.tail,q.acc++[f b (q.right.headD false)]⟩ := by
        simp [step,h]
      rw [stepEq]
      change bs.length=_ ∧ q.right.tail.length=_ ∧
        (q.acc++[f b (q.right.headD false)]).length≤_
      simp only [List.length_tail,List.length_append,List.length_singleton]
      simp only [h,List.length_cons] at L
      omega

private theorem keep (f : Bool→Bool→Bool) (s : Scan) (eq : s.left.length=s.right.length) :
    (step f s).left.length=(step f s).right.length ∧
      (step f s).acc++List.zipWith f (step f s).left (step f s).right =
        s.acc++List.zipWith f s.left s.right := by
  rcases s with ⟨l,r,a⟩
  cases l with
  | nil => exact ⟨eq,rfl⟩
  | cons b bs =>
    cases r with
    | nil => simp at eq
    | cons c cs =>
      have e : step f ⟨b::bs,c::cs,a⟩=⟨bs,cs,a++[f b c]⟩ := rfl
      rw [e]
      simp only [List.length_cons] at eq
      refine ⟨?_,by simp [List.append_assoc]⟩
      change bs.length=cs.length
      omega

theorem suffix (f : Bool→Bool→Bool) (s : Scan) (eq : s.left.length=s.right.length) (i : Nat) :
    (after f s i).acc++List.zipWith f (after f s i).left (after f s i).right =
      s.acc++List.zipWith f s.left s.right := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have sz := after_sizes f s eq i
    change (step f (after f s i)).acc++List.zipWith f (step f (after f s i)).left
      (step f (after f s i)).right = _
    rw [(keep f (after f s i) (sz.1.trans (by rw [eq,sz.2.1]))).2]
    exact ih

def Zipped := {a : Word × Word // a.1.length=a.2.length}
def source (a : Zipped) := pair a.val.1 a.val.2
def seed (a : Zipped) : Scan := ⟨a.val.1,a.val.2,[]⟩

private theorem plen (a b : Word) : (pair a b).length=2*a.length+1+b.length :=
  SharpUpper.Canonical.pair_length a b

set_option maxHeartbeats 1200000 in
/-- Truly uniform synchronous scan of two actual same-width input words.
No input lookup, table, or program depending on payload width. -/
theorem actual_zip (f : Bool → Bool → Bool) :
    Computes source (fun a=>List.zipWith f a.val.1 a.val.2) := by
  let N (a : Zipped) := a.val.1.length+1
  let state (a : Zipped) (i : Nat) := (after f (seed a) i).file
  have read := copy source
  have launch : Prints source (fun a=>state a 0) :=
    read.first.both (read.second.both (constant _ []))
  have sz (a : Zipped) (i : Nat) := after_sizes f (seed a) a.property i
  have bounds (a : Zipped) : N a ≤ 4*((state a 0).length+1)^1 ∧
      ∀ i≤N a,(state a i).length ≤ 4*((state a 0).length+1)^1 := by
    have S : (state a 0).length = 2*a.val.1.length+1+(2*a.val.2.length+1) := by
      simp [state,after,seed,Scan.file,plen]
    rw [S]
    refine ⟨by simp only [pow_one,N]; omega,?_⟩
    intro i hi
    obtain ⟨l,r,ac⟩ := sz a i
    change (after f (seed a) i).left.length=a.val.1.length-i at l
    change (after f (seed a) i).right.length=a.val.2.length-i at r
    change (after f (seed a) i).acc.length≤0+i at ac
    simp only [state,Scan.file,plen,pow_one]
    have il : i≤a.val.1.length+1 := hi
    omega
  have cb : Computes (fun p : Σ a : Zipped, Fin (N a)=>false::state p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::state p.1 (p.2.val+1)) := by
    apply ((tick f).reindex (fun p : Σ a : Zipped, Fin (N a)=>
      after f (seed p.1) p.2.val)).congr
    intro p
    apply congrArg₂ List.cons _ rfl
    have e := (sz p.1 p.2.val).1
    have b := p.2.isLt
    change (after f (seed p.1) p.2.val).left.length=p.1.val.1.length-p.2.val at e
    cases h:(after f (seed p.1) p.2.val).left with
    | nil =>
      simp only [h,List.length_nil] at e
      simp [N,show p.2.val+1=p.1.val.1.length+1 by dsimp [N] at b; omega]
    | cons z zs =>
      simp only [h,List.length_cons] at e
      have ne : p.2.val+1≠N p.1 := by dsimp [N]; omega
      simp [ne]
  have run := @computes_trajectory Zipped N state (fun a=>Nat.succ_pos _) 4 1
    (fun a=>(bounds a).1) (fun a i hi=>(bounds a).2 i hi) cb
  have finish : Prints (fun a=>state a (N a)) (fun a=>List.zipWith f a.val.1 a.val.2) := by
    apply (copy (fun a=>state a (N a))).second.second.congr
    intro a
    have q := suffix f (seed a) a.property (N a)
    have l : (after f (seed a) (N a)).left=[] := by
      apply List.length_eq_zero_iff.mp
      rw [(sz a (N a)).1]
      exact Nat.sub_eq_zero_of_le (by simp [seed,N])
    rw [l,List.zipWith_nil_left,List.append_nil] at q
    simpa only [seed,List.nil_append] using q
  exact launch.computes.then_ (run.then_ finish.computes)

#print axioms tick
#print axioms after_sizes
#print axioms suffix
#print axioms actual_zip
end SharpETH.GeneralSender.TannerZip



