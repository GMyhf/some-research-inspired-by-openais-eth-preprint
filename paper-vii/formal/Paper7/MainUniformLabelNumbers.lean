import Paper7.MainUniformBoundedLoop
import Paper7.NativeHermiteMeshRecords

/-! Unary table lookups for the polynomial-size finite label design.
Each indexed entry has a fixed width. The ordinary reader computes
both slice offsets and counts occupied one cells to recover its value. -/
noncomputable section
namespace Paper7.MainUniform.Numbers
open NativeDfsControl NativeDfsControl.Files NativeMoment
open MainUniform.Hermite.Layer
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
abbrev N {α:Type} (s:α→Word) (f:α→ℕ):=Computes s (fun x=>tally (f x))

theorem plus {α:Type} {s:α→Word} {a b:α→ℕ} (x:N s a) (y:N s b):N s (fun i=>a i+b i):=
  (x.append y).congr (fun _=>(List.replicate_add ..).symm)
theorem mul {α:Type} {s:α→Word} {a b:α→ℕ} (x:N s a) (y:N s b):N s (fun i=>a i*b i):=by
  let ctx:=fun i=>pair (tally (a i)) (tally (b i))
  exact (x.both y).then_ (multiply_tallies (copy ctx).first (copy ctx).second).computes
theorem minus {α:Type} {s:α→Word} {a b:α→ℕ} (x:N s a) (y:N s b):N s (fun i=>a i-b i):=by
  apply ((x.both y).then_ (difference _ _).computes).congr
  intro i;simp only [tally,List.length_replicate]
theorem lt_ {α:Type} {s:α→Word} {a b:α→ℕ} (x:N s a) (y:N s b):Computes s (fun i=>[decide (a i<b i)]):=by
  apply ((x.both y).then_ (lessThan _ _).computes).congr
  intro i;simp only [tally,List.length_replicate]
theorem equals {α:Type} {s:α→Word} {a b:α→ℕ} (x:N s a) (y:N s b):Computes s (fun i=>[decide (a i=b i)]):=by
  apply (Loops.choose (lt_ x y) (constant s [false]).computes
    (Loops.choose (lt_ y x) (constant s [false]).computes (constant s [true]).computes)).congr
  intro i;by_cases h:a i<b i
  · simp [h,Nat.ne_of_lt h]
  by_cases k:b i<a i
  · simp [h,k,Nat.ne_of_gt k]
  · have same:a i=b i:=by omega
    simp [same]

theorem const {α:Type} (s:α→Word) (v:ℕ):N s (fun _=>v):=(constant s (tally v)).computes
theorem timesPower {α:Type} {s:α→Word} {f:α→ℕ} (d:ℕ) (p:N s f):N s (fun i=>f i^d):=by
  induction d with
  | zero=>simpa only [pow_zero] using const s 1
  | succ d ih=>simpa only [pow_succ] using mul ih p

theorem quot {α:Type} {s:α→Word} {a b:α→ℕ} (x:N s a) (y:N s b) (pos:∀i,0<b i):N s (fun i=>a i/b i):=by
  let ctx:=fun i=>pair (tally (a i)) (tally (b i))
  exact (x.both y).then_ (NativePublicNumbers.quotient_from ctx a b pos (copy ctx).first (copy ctx).second).computes

theorem rem_ {α:Type} {s:α→Word} {a b:α→ℕ} (x:N s a) (y:N s b) (pos:∀i,0<b i):N s (fun i=>a i%b i):=by
  apply (minus x (mul y (quot x y pos))).congr;intro i
  have v:=Nat.mod_add_div (a i) (b i)
  exact congrArg tally (show a i-b i*(a i/b i)=a i%b i by omega)

theorem chooseN {α:Type} {s:α→Word} {a b:α→ℕ} {f:α→Bool}
    (p:Computes s (fun i=>[f i])) (x:N s a) (y:N s b):N s (fun i=>if f i then a i else b i):=by
  apply (Loops.choose p x y).congr;intro i;dsimp only;cases f i <;>rfl

theorem between {α:Type} {s l a r:α→Word} (off:N s (fun i=>(l i).length)) (size_:N s (fun i=>(a i).length))
    (raw:Computes s (fun i=>l i++(a i++r i))):Computes s a:=by
  have last:=((off.both raw).then_ (splitAt_ l (fun i=>a i++r i) (fun i=>tally (l i).length)
    (fun i=>by simp only [tally,List.length_replicate])).computes).second
  exact ((size_.both last).then_ (splitAt_ a r (fun i=>tally (a i).length)
    (fun i=>by simp only [tally,List.length_replicate])).computes).first

def cell (w n:ℕ):Word:=tally (min n w)++List.replicate (w-min n w) false
theorem cell_size (w n:ℕ):(cell w n).length=w:=by
  simp only [cell,tally,List.length_append,List.length_replicate];omega
def keep (b:Bool):Word:=if b then [true] else []
theorem ones (n:ℕ):(List.replicate n true).flatMap keep=tally n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [List.replicate_succ,List.flatMap_cons,ih];rfl
theorem zeros (n:ℕ):(List.replicate n false).flatMap keep=[]:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [List.replicate_succ,List.flatMap_cons,ih];rfl

def bank (w n:ℕ) (f:ℕ→ℕ):Word:=blocks n (fun i=>cell w (f i))
theorem bank_size (w n:ℕ) (f:ℕ→ℕ):(bank w n f).length=n*w:=blocks_length _ _ _ (fun _=>cell_size ..)
theorem front (w n i:ℕ) (f:ℕ→ℕ) (hi:i<n):
    bank w n f=bank w i f++(cell w (f i)++bank w (n-(i+1)) (fun j=>f (i+1+j))):=by
  have eq_:i+1+(n-(i+1))=n:=by omega
  have h:=NativeHermiteMachine.Mesh.blocks_split (i+1) (n-(i+1)) (fun j=>cell w (f j))
  rw [eq_] at h
  change bank w n f=(bank w (i+1) f)++_ at h
  rw [h];simp only [bank,blocks,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.append_assoc]

theorem read {α:Type} {s:α→Word} (w n k:α→ℕ) (f:α→ℕ→ℕ) (inside:∀p,k p<n p) (fit:∀p,f p (k p)≤w p)
    (width:N s w) (ix:N s k) (raw:Computes s (fun p=>bank (w p) (n p) (f p))):N s (fun p=>f p (k p)):=by
  let l:=fun p=>bank (w p) (k p) (f p)
  let m:=fun p=>cell (w p) (f p (k p))
  let r:=fun p=>bank (w p) (n p-(k p+1)) (fun j=>f p (k p+1+j))
  have off:N s (fun p=>(l p).length):=(mul ix width).congr (fun p=>by simp only [l,bank_size])
  have sz:N s (fun p=>(m p).length):=width.congr (fun p=>by simp only [m,cell_size])
  have data_:Computes s (fun p=>l p++(m p++r p)):=raw.congr (fun p=>front _ _ _ _ (inside p))
  apply ((between off sz data_).then_ (substitute m keep).computes).congr;intro p
  simp only [m,cell,List.flatMap_append,ones,zeros,List.append_nil,Nat.min_eq_left (fit p),tally]

end Paper7.MainUniform.Numbers
#print axioms Paper7.MainUniform.Numbers.read
