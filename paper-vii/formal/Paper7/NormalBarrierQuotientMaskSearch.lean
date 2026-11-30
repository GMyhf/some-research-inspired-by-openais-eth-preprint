import Paper7.NormalBarrierTracePhysicalClock
import Paper7.NormalBarrierTracePhysicalSliceFile

/-! Enumerate all masks of a measured short width, retain the first passing
mask, and return both its success bit and its data. The charged predicate
runs on the entire original context plus the current binary mask. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.MaskSearch
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Found where
  yes : Bool
  index : ℕ
def replace_ (old : Found) (b : Bool) (j : ℕ) := if old.yes then old else if b then ⟨true,j⟩ else old
def prefix_ (f : ℕ→Bool) : ℕ→Found
  | 0 => ⟨false,0⟩
  | j+1 => replace_ (prefix_ f j) (f j) j
def record_ (k : ℕ) (p : Found) := p.yes::mask k p.index

theorem good (f : ℕ→Bool) (j : ℕ) :
    (prefix_ f j).yes=true ↔ ∃i<j,f i=true := by
  induction j with
  | zero => simp [prefix_]
  | succ j ih =>
    constructor
    · intro ok
      by_cases done_ : (prefix_ f j).yes=true
      · obtain ⟨i,hi,h⟩ := ih.mp done_;exact ⟨i,by omega,h⟩
      · by_cases hit : f j=true
        · exact ⟨j,by omega,hit⟩
        · simp [prefix_,replace_,done_,hit] at ok
    · rintro ⟨i,hi,h⟩
      by_cases done_ : (prefix_ f j).yes=true
      · simp [prefix_,replace_,done_]
      · have e : i=j := by
          by_contra ne;exact done_ (ih.mpr ⟨i,by omega,h⟩)
        subst i;simp [prefix_,replace_,done_,h]

theorem correct (f : ℕ→Bool) (n : ℕ) (ok : (prefix_ f n).yes=true) :
    (prefix_ f n).index<n ∧ f (prefix_ f n).index=true := by
  induction n with
  | zero => cases ok
  | succ n ih =>
    by_cases already : (prefix_ f n).yes=true
    · have e : prefix_ f (n+1)=prefix_ f n := by simp [prefix_,replace_,already]
      rw [e];exact ⟨(ih already).1.trans (Nat.lt_succ_self _),(ih already).2⟩
    · by_cases b : f n=true
      · simp [prefix_,replace_,already,b]
      · simp [prefix_,replace_,already,b] at ok

variable {α : Type}
def rounds (k : α→ℕ) (x : α) := 2^k x
abbrev Job (k : α→ℕ) := Σx,Fin (rounds k x)
def query (s : α→Word) (k : α→ℕ) (v : Job k) := Files.pair (s v.1) (mask (k v.1) v.2.val)
def state (s : α→Word) (k : α→ℕ) (f : α→ℕ→Bool) (x : α) (j : ℕ) :=
  Files.pair (s x) (Files.pair (mask (k x) j) (record_ (k x) (prefix_ (f x) j)))
def out (k : α→ℕ) (f : α→ℕ→Bool) (x : α) := record_ (k x) (prefix_ (f x) (rounds k x))

theorem file (s : α→Word) (k : α→ℕ) (f : α→ℕ→Bool) (g : α→ℕ)
    (positive : ∀x,0<g x) (width : Prints s (fun x=>tally (k x)))
    (predicate : TraceClock.Runs (query s k) (fun v=>[f v.1 v.2.val]) (fun v=>g v.1)) :
    TraceClock.Runs s (out k f) (fun x=>rounds k x*g x) := by
  let n := rounds k
  let st := state s k f
  let start := TraceClock.from_ n st
  let stop := TraceClock.into n st
  let here := fun v : Job k => mask (k v.1) v.2.val
  let old := fun v : Job k=>prefix_ (f v.1) v.2.val
  let rec_ := fun v : Job k=>record_ (k v.1) (old v)
  let hdr := fun v : Job k=>s v.1
  let sub := fun v : Job k=>Files.pair (here v) (rec_ v)
  let answer := fun v : Job k=>[f v.1 v.2.val]
  let ctx := fun v : Job k=>Files.pair (answer v) (start v)
  have skip := dropOne (fun _ : Job k=>false) (fun v=>st v.1 v.2.val)
  have head : Prints start hdr := skip.then_ (fst_ hdr sub)
  have middle := skip.then_ (snd_ hdr sub)
  have position : Prints start here := middle.then_ (fst_ here rec_)
  have kept : Prints start rec_ := middle.then_ (snd_ here rec_)
  have asking : Prints start (query s k) := head.both position
  have base := snd_ answer start
  have got := fst_ answer start
  let yes := fun v : Job k=>(old v).yes
  let previous := fun v : Job k=>mask (k v.1) (old v).index
  have prior := base.then_ kept
  have found := prior.then_ (takeBit yes previous)
  have win := (base.then_ position).tag true
  have replacement : Prints ctx (fun v=>record_ (k v.1) (prefix_ (f v.1) (v.2.val+1))) :=
    (NativeDfsLeaf.MaskFile.choose found prior (NativeDfsLeaf.MaskFile.choose got win prior)).congr (fun v=>by
      cases h:(old v).yes <;> cases r:f v.1 v.2.val <;> simp [prefix_,replace_,record_,show prefix_ (f v.1) v.2.val=old v from rfl,h,r,yes,rec_,here])
  let over := fun v : Job k=>decide (v.2.val+1=n v.1)
  let next := fun v : Job k=>mask (k v.1) (v.2.val+1)
  have inc : Prints ctx (fun v=>over v::next v) := (base.then_ position).then_
    (advanced.reindex (fun v : Job k=>(⟨k v.1,v.2.val,v.2.isLt⟩:Cursor)))
  have post : Prints ctx stop := (inc.then_ (takeBit over next)).append ((base.then_ head).both ((inc.then_ (dropOne over next)).both replacement))
  have kernel := TraceClock.around (fun v : Job k=>positive v.1) asking predicate post 1 0 (by intro v;simp)
  have z := BinaryModulus.Physical.Slice.zeros width
  have init : Prints s (fun x=>st x 0) := (copy s).both (z.both (z.tag false))
  let final_ := fun x=>st x (n x)
  let idx := fun x=>mask (k x) (n x)
  have read_ : Prints final_ (out k f) := (snd_ s (fun x=>Files.pair (idx x) (out k f x))).then_ (snd_ idx (out k f))
  obtain ⟨B,b,bound⟩ := width.size_bound
  have sizes (x : α) (j : ℕ) (_ : j≤n x) : (st x j).length≤(4+4*B)*((s x).length+1)^(b+1) := by
    have wk : k x≤B*((s x).length+1)^b := by simpa only [tally,List.length_replicate] using bound x
    have grow : ((s x).length+1)^b ≤ ((s x).length+1)^(b+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have base_ : (s x).length+1≤((s x).length+1)^(b+1) := Nat.le_self_pow (by omega) _
    have credit := Nat.mul_le_mul_left B grow
    simp only [st,state,record_,NativeDfsLeaf.Product.pair_size,List.length_cons,NativeDfsLeaf.MaskFile.size]
    rw [Nat.add_mul,Nat.mul_assoc];omega
  exact TraceClock.repeated s (out k f) n g st (fun x=>Nat.two_pow_pos _) positive (4+4*B) (b+1) sizes init read_ kernel

end Paper7.NormalBarrier.QuotientRecovery.MaskSearch

#print axioms Paper7.NormalBarrier.QuotientRecovery.MaskSearch.file
#print axioms Paper7.NormalBarrier.QuotientRecovery.MaskSearch.correct
