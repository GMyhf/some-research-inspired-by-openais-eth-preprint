import Paper7.MainUniformWordFiles

/-! The ordinary loop adds or multiplies an actual indexed array of
fixed-width integer words. Binary accumulators retain their fixed size
even when the corresponding untruncated integers are very large. -/
noncomputable section
namespace Paper7.MainUniform.Words.Fold
open NativeDfsControl NativeDfsControl.Files NativeBinary Numbers
open EffectivePrecision
open FinitePrecision (Word)
open scoped BigOperators

def op (times:Bool):RingOp:=if times then .mul else .add
def start (times:Bool):ℕ:=if times then 1 else 0
def partial_ (times:Bool) (f:ℕ→ℤ):ℕ→ℤ
  | 0=>start times
  | n+1=>operation (op times) (partial_ times f n) (f n)

structure Array where
  w : ℕ
  n : ℕ
  alive : 0<n
  bits : 0<w
  values : Fin n→ℤ
def Array.data (p:Array):Files.Word:=Words.bank p.w p.n (expansion p.values)
def Array.file (p:Array):Files.Word:=pair (tally p.w) (pair (tally p.n) p.data)
def Array.frame (p:Array) (times:Bool) (j:ℕ):Files.Word:=pair p.file (pair (tally j)
  (encode p.w (partial_ times (expansion p.values) j:Word p.w)))
abbrev Live:=Σp:Array,Fin p.n
def src (times:Bool) (z:Live):Files.Word:=z.1.frame times z.2.val

theorem step (times:Bool):Computes (src times) (fun z=>decide (z.2.val+1=z.1.n)::z.1.frame times (z.2.val+1)):=by
  let s:=src times;let w:=fun z:Live=>z.1.w
  let old:=fun z:Live=>partial_ times (expansion z.1.values) z.2.val
  have raw:Computes s s:=(copy s).computes
  have width:N s w:=raw.first.first
  have n:N s (fun z=>z.1.n):=raw.first.second.first
  have j:N s (fun z=>z.2.val):=raw.second.first
  have prev:Out s w old:=raw.second.second
  have val_:=read s w (fun z=>z.1.n) (fun z=>z.1.values) Sigma.snd width j raw.first.second.second
  have updated:=arithmetic s w old (fun z=>z.1.values z.2) (op times) prev val_
  have next:=plus j (const s 1)
  apply ((equals next n).append (raw.first.both (next.both updated))).congr;intro z
  simp only [Array.frame,partial_,expanded,List.cons_append,List.nil_append,w,old]

theorem core (times:Bool):Out Array.file Array.w (fun p=>partial_ times (expansion p.values) p.n):=by
  have sz (p:Array) (j:ℕ) (live:j≤p.n):(p.frame times j).length≤8*(p.file.length+1)^1:=by
    have z:p.file.length=2*p.w+2*p.n+p.data.length+2:=by
      simp only [Array.file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
    simp only [Array.frame,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,encode_length,pow_one];omega
  have initial:Prints Array.file (fun p=>encode p.w (start times:Word p.w)):=Hermite.little _ _ _ (fun p=>by
    have h:=Nat.pow_le_pow_right (by decide:0<2) p.bits
    change 2^1≤2^p.w at h;cases times <;>simp only [start,Bool.false_eq_true,if_false,if_true] <;>omega)
    (copy Array.file).first (constant _ (tally (start times)))
  have first:Prints Array.file (fun p=>p.frame times 0):=by
    apply ((copy Array.file).both ((constant _ []).both initial)).congr;intro p
    simp only [Array.frame,partial_,Int.cast_natCast];rfl
  exact Loops.bounded Array.file _ Array.n (fun p=>p.frame times) Array.alive 8 1 sz 1 1 (fun p=>by
    simp only [Array.file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,Nat.one_mul,pow_one];omega)
    first (copy _).second.second (step times)

theorem add_eq (f:ℕ→ℤ) (n:ℕ):partial_ false f n=∑i∈Finset.range n,f i:=by
  induction n with
  | zero=>simp [partial_,start]
  | succ n ih=>rw [partial_,Finset.sum_range_succ,ih];rfl

theorem mul_eq (f:ℕ→ℤ) (n:ℕ):partial_ true f n=∏i∈Finset.range n,f i:=by
  induction n with
  | zero=>simp [partial_,start]
  | succ n ih=>rw [partial_,Finset.prod_range_succ,ih];rfl

theorem apply_ {α:Type} (s:α→Files.Word) (w n:α→ℕ) (f:(x:α)→Fin (n x)→ℤ) (times:Bool)
    (positive:∀x,0<w x) (alive:∀x,0<n x) (width:N s w) (count:N s n)
    (values:Out (fun q:Σx,Fin (n x)=>pair (s q.1) (tally q.2.val)) (w∘Sigma.fst) (fun q=>f q.1 q.2)):
    Out s w (fun x=>if times then ∏i,f x i else ∑i,f x i):=by
  let a:=fun x=>(⟨w x,n x,alive x,positive x,f x⟩:Array)
  have data:=write s w n f alive count values
  have input:Computes s (Array.file∘a):=width.both (count.both data)
  apply (input.then_ ((core times).reindex a)).congr;intro x
  cases times with
  | false=>
    change encode (w x) ((partial_ false (expansion (f x)) (n x)):Word (w x))=encode (w x) ((∑i,f x i:ℤ):Word (w x))
    rw [add_eq,←Fin.sum_univ_eq_sum_range];simp only [expanded]
  | true=>
    change encode (w x) ((partial_ true (expansion (f x)) (n x)):Word (w x))=encode (w x) ((∏i,f x i:ℤ):Word (w x))
    rw [mul_eq,←Fin.prod_univ_eq_prod_range];simp only [expanded]
end Paper7.MainUniform.Words.Fold
#print axioms Paper7.MainUniform.Words.Fold.core
#print axioms Paper7.MainUniform.Words.Fold.apply_
