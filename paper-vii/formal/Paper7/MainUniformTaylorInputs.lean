import Paper7.MainUniformWalkMatrix
import Paper7.MainUniformTaylorProduct

/-! Factorials and the coefficients of products of actual affine
factors can be read by a single indexed ordinary-file routine. All
signed data occupy finite binary words; the initial input contains the
original parameters, not precomputed factorials or Taylor coefficients. -/
noncomputable section
namespace Paper7.MainUniform.Taylor
open Scope NativeDfsControl NativeDfsControl.Files Numbers Polynomial
open scoped Polynomial BigOperators

theorem range_factorial (n:ℕ):(∏j∈Finset.range (n+1),if j=0 then (1:ℤ) else (j:ℤ))=(n.factorial:ℤ):=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Finset.prod_range_succ,ih,Nat.factorial_succ];simp [mul_comm]

theorem factorial {α:Type} (s:α→Word) (w n:α→ℕ) (pos:∀x,0<w x) (fit:∀x,n x+1<2^w x)
    (width:N s w) (count:N s n):Words.Out s w (fun x=>((n x).factorial:ℤ)):=by
  let f:=fun (x:α) (j:Fin (n x+1))=>if j.val=0 then (1:ℤ) else (j.val:ℤ)
  let r:=fun z:Σx,Fin (n x+1)=>pair (s z.1) (tally z.2.val)
  have xx:Computes r (s∘Sigma.fst):=(copy r).computes.first
  have ix:N r (fun z=>z.2.val):=(copy r).computes.second
  have wr:=xx.then_ (width.reindex Sigma.fst)
  have num:=Words.nat_word r (w∘Sigma.fst) (fun z=>z.2.val) (fun z=>z.2.isLt.trans (fit z.1)) wr ix
  have one:=Words.nat_word r (w∘Sigma.fst) (fun _=>1)
    (fun z=>(Nat.le_add_left 1 (n z.1)).trans_lt (fit z.1)) wr (const r 1)
  have item:Words.Out r (w∘Sigma.fst) (fun z=>f z.1 z.2):=by
    apply (Loops.choose (equals ix (const r 0)) one num).congr;intro z
    dsimp only [f];simp only [decide_eq_true_eq];split_ifs <;>rfl
  apply (Words.Fold.apply_ s w (fun x=>n x+1) f true pos (fun _=>Nat.succ_pos _) width (plus count (const s 1)) item).congr
  intro x;dsimp only
  simp only [if_true]
  rw [show (∏i,f x i)=((n x).factorial:ℤ) by
    rw [←range_factorial,←Fin.prod_univ_eq_prod_range]]

theorem coefficient {α:Type} (s:α→Word) (w n J:α→ℕ) (j:(x:α)→Fin (J x)) (a b:(x:α)→Fin (n x)→ℤ)
    (pos:∀x,0<w x) (factors:∀x,0<n x) (orders:∀x,0<J x)
    (width:N s w) (count:N s n) (length_:N s J) (idx:N s (fun x=>(j x).val))
    (left:Words.Out (fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)) (w∘Sigma.fst) (fun z=>a z.1 z.2))
    (right:Words.Out (fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)) (w∘Sigma.fst) (fun z=>b z.1 z.2)):
    Words.Out s w (fun x=>(∏h:Fin (n x),(C (a x h)+C (b x h)*X)).coeff (j x).val):=by
  let p:=fun x=>(⟨w x,n x,J x,pos x,factors x,orders x,a x,b x⟩:Product)
  have params:Computes s (fun x=>tuple (p x).dims):=width.both (count.both (length_.both (constant s []).computes))
  have ap:=Words.write s w n a factors count left
  have bp:=Words.write s w n b factors count right
  have data_:Computes s (Product.file∘p):=params.both (ap.both bp)
  have bank:=data_.then_ (Product.compiled.reindex p)
  have out:=Words.read s w J (fun x=>(p x).value (n x)) j width idx bank
  apply out.congr;intro x;dsimp only [Product.value]
  exact congrArg (fun f:ℤ[X]=>NativeBinary.encode (w x) ((f.coeff (j x).val):FinitePrecision.Word (w x))) (p x).finite

end Paper7.MainUniform.Taylor
#print axioms Paper7.MainUniform.Taylor.factorial
#print axioms Paper7.MainUniform.Taylor.coefficient
