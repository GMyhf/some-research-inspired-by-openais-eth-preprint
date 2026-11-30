import Paper7.MainUniformJetCongruence
import Paper7.MainUniformSignedLiteral

/-! Leaf, affine complement, and variable-length sum/product routines used
by the source compiler. The same tape operations handle empty folds. -/
noncomputable section
namespace Paper7.MainUniform.JetTerms
open Postfix JetCompilation SignedLiteral NativeDfsControl NativeDfsControl.Files Numbers Polynomial
open scoped BigOperators Polynomial
def zeroArg (w:ℕ):Arg:=arg w 0 1
def embed (J w:ℕ) (a:Arg):Term J:=.atom (fun j=>if j.val=0 then a else zeroArg w)
def scalar (J w:ℕ) (z:ℤ):Term J:=embed J w (arg w z 1)
def complement (w:ℕ) (a:Term J):Term J:=.binary false (scalar J w 1) (.binary true (scalar J w (-1)) a)

theorem zero_arg {S:Type} [CommRing S] [Algebra ℚ S] (w:ℕ) (x:ℕ→S) (width:2≤w):atomValue w x (zeroArg w)=0:=by
  rw [zeroArg,SignedLiteral.value w 0 1 x (small _ width (by decide)) (small _ width (by decide))]
  simp
theorem embed_eval {S:Type} [CommRing S] [Algebra ℚ S] (w:ℕ) (a:Arg) (x:ℕ→S) (width:2≤w):
    Same J (meaning w x (embed J w a)) (C (atomValue w x a)):=by
  intro j;rw [embed,meaning,atom_coeff,coeff_C]
  by_cases low:j.val=0
  · simp only [low,if_pos,eq_self]
  · simp [low,zero_arg _ _ width]
theorem scalar_eval {S:Type} [CommRing S] [Algebra ℚ S] (w:ℕ) (z:ℤ) (x:ℕ→S) (width:2≤w) (fit:z.natAbs≤1):
    Same J (meaning w x (scalar J w z)) (C (z:S)):=by
  have h:=embed_eval (J:=J) w (arg w z 1) x width
  rw [SignedLiteral.value w z 1 x (small _ width fit) (small _ width (by decide))] at h
  simpa only [Int.cast_one,div_one,map_intCast] using h

theorem complement_eval {S:Type} [CommRing S] [Algebra ℚ S] (w:ℕ) (a:Term J) (r:S[X]) (x:ℕ→S) (width:2≤w)
    (h:Same J (meaning w x a) r):Same J (meaning w x (complement w a)) (1-r):=by
  have one:=scalar_eval (J:=J) w 1 x width (by decide)
  have minus:=scalar_eval (J:=J) w (-1) x width (by decide)
  simpa only [Int.cast_one,Int.cast_neg,map_one,map_neg,neg_one_mul,sub_eq_add_neg] using one.add (minus.mul h)

theorem zero_ {α:Type} {s:α→Word} {w:α→ℕ} (width:N s w) (p:∀x,0<w x):Computes s (fun x=>(zeroArg (w x)).file):=
  SignedLiteral.arg_ (Taylor.zero_ s w width) (Taylor.one_ s w p width)
theorem embed_ {α:Type} {s:α→Word} {J w:α→ℕ} (a:α→Arg) (orders:N s J) (width:N s w) (p:∀x,0<w x) (data:Computes s (Arg.file∘a)):
    Computes s (fun x=>(embed (J x) (w x) (a x)).file):=by
  let src:=fun z:Σx,Fin (J x)=>pair (s z.1) (tally z.2.val)
  have top:Computes src (s∘Sigma.fst):=(copy src).computes.first
  have v:=top.then_ (data.reindex Sigma.fst)
  have z:=top.then_ ((zero_ width p).reindex Sigma.fst)
  apply Postfix.atom_ s J _ orders
  apply (Loops.choose (equals (copy src).computes.second (const src 0)) v z).congr
  intro h;dsimp only [Function.comp_apply];simp only [decide_eq_true_eq];split_ifs <;>rfl

theorem blank {α:Type} {s:α→Word} {J w:α→ℕ} (orders:N s J) (width:N s w) (p:∀x,0<w x):Computes s (fun x=>(scalar (J x) (w x) 0).file):=
  embed_ (fun x=>zeroArg (w x)) orders width p (zero_ width p)
theorem one {α:Type} {s:α→Word} {J w:α→ℕ} (orders:N s J) (width:N s w) (p:∀x,0<w x):Computes s (fun x=>(scalar (J x) (w x) 1).file):=
  embed_ _ orders width p (SignedLiteral.arg_ (Taylor.one_ s w p width) (Taylor.one_ s w p width))
theorem neg {α:Type} {s:α→Word} {J w:α→ℕ} (orders:N s J) (width:N s w) (p:∀x,0<w x):Computes s (fun x=>(scalar (J x) (w x) (-1)).file):=
  embed_ _ orders width p (SignedLiteral.arg_ (SignedLiteral.negOne p width) (Taylor.one_ s w p width))
theorem complement_ {α:Type} {s:α→Word} {J w:α→ℕ} (a:(x:α)→Term (J x)) (orders:N s J) (width:N s w) (p:∀x,0<w x)
    (v:Computes s (fun x=>(a x).file)):Computes s (fun x=>(complement (w x) (a x)).file):=
  Postfix.binary_ s J (fun _=>false) _ _ (constant s [false]).computes (one orders width p)
    (Postfix.binary_ s J (fun _=>true) _ a (constant s [true]).computes (neg orders width p) v)
theorem choose {α:Type} {s:α→Word} {J:α→ℕ} {f:α→Bool} {a b:(x:α)→Term (J x)}
    (flag:Computes s (fun x=>[f x])) (l:Computes s (fun x=>(a x).file)) (r:Computes s (fun x=>(b x).file)):
    Computes s (fun x=>(if f x then a x else b x).file):=(Loops.choose flag l r).congr (fun x=>by split_ifs <;>rfl)

theorem embed_ok (B w m:ℕ) (width:2≤w) (a:Arg) (v:LeafOK B w m a):valid B w m (embed J w a):=by
  intro j;change LeafOK B w m (if j.val=0 then a else zeroArg w);split
  · exact v
  · exact legal _ _ _ _ _ (small _ width (by decide)) (by decide)
theorem scalar_ok (B w m:ℕ) (width:2≤w) (z:ℤ):valid B w m (scalar J w z):=
  embed_ok _ _ _ width _ (legal _ _ _ _ _ (small _ width (by decide)) (by decide))
theorem complement_ok (B w m:ℕ) (width:2≤w) (a:Term J) (h:valid B w m a):valid B w m (complement w a):=
  ⟨scalar_ok B w m width 1,scalar_ok B w m width (-1),h⟩
theorem fold_ok (B w m:ℕ) (b:Bool) (a:Term J) (xs:List (Term J)) (v:valid B w m a)
    (ok:∀t∈xs,valid B w m t):valid B w m (Term.folded b a xs):=by
  induction xs generalizing a with
  | nil=>exact v
  | cons t ts ih=>exact ih (.binary b a t) ⟨v,ok _ List.mem_cons_self⟩ (fun y hy=>ok y (List.mem_cons_of_mem _ hy))
end Paper7.MainUniform.JetTerms
#print axioms Paper7.MainUniform.JetTerms.complement_eval
#print axioms Paper7.MainUniform.JetTerms.complement_
