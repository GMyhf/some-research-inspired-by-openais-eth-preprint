import Paper7.AlgebraPermissionSparseControlled

/-! A finite-precision phase can read any finite family of preceding low
words. Its numerator and exponent depend on the readings, and divisibility
is checked only on the branch where the quotient is actually requested.
The ordinary code also checks inverses only under its execution guard. -/
namespace Paper7.SparsePhaseProgram
open FinitePrecision PromisePrecision SparseControlPhase TruncatedProbeMenu
variable {S I:Type}
abbrev readings {c n:ℕ} (obs:Fin n→S→Word c) (s:S):Fin n→Word c:=fun i=>obs i s

inductive Run (raw:I→S→ℤ) (c:ℕ) : List ℕ→(S→Prop)→(w:ℕ)→(S→Word w)→Prop
  | input (G) (w:ℕ) (i:I):Run raw c [] G w (fun s=>(raw i s:Word w))
  | constant (L) (G) (w:ℕ) (b:ℤ):Run raw c L G w (fun _=>(b:Word w))
  | on {L G H w f g}:Run raw c L G w f→(∀s,H s→G s ∧ f s=g s)→Run raw c L H w g
  | add {L G w f g}:Run raw c L G w f→Run raw c L G w g→Run raw c L G w (fun s=>f s+g s)
  | sub {L G w f g}:Run raw c L G w f→Run raw c L G w g→Run raw c L G w (fun s=>f s-g s)
  | mul {L G w f g}:Run raw c L G w f→Run raw c L G w g→Run raw c L G w (fun s=>f s*g s)
  | reciprocal {L G w f g}:Run raw c L G w f→(∀s,G s→f s*g s=1)→Run raw c L G w g
  | project {L G w h f} (small:h≤w):Run raw c L G w f→Run raw c L G h (fun s=>narrow small (f s))
  | section {L G w h f} (width:h≤w) (seen:h≤c):Run raw c L G h f→Run raw c L G w (fun s=>(f s).val)
  | select {L G w h f} (small:h≤c):Run raw c L G h f→(g:Word h→S→Word w)→
      (∀b,Run raw c L (fun s=>G s ∧ f s=b) w (g b))→Run raw c L G w (fun s=>g (f s) s)
  | keep {L G w f} (a:ℕ):Run raw c L G w f→Run raw c (a::L) G w f
  | phase {L w a n} (obs:Fin n→S→Word c) (read:∀i,Run raw c L (fun _=>True) c (obs i))
      (b:(Fin n→Word c)→ℕ) (bound:∀t,b t≤a) (f:∀t,S→Word (b t+w))
      (num:∀t,Run raw c L (fun s=>readings obs s=t) (b t+w) (f t))
      (legal:∀s,2^(b (readings obs s))∣(f (readings obs s) s).val):
      Run raw c (a::L) (fun _=>True) w (fun s=>publicShift w (b (readings obs s)) (f (readings obs s) s))

open Finset Polynomial SparseAtlas SparseRadix SparseSchedule SparseTag
variable [Fintype S] [Nonempty S] [DecidableEq S]

omit [Fintype S] [Nonempty S] [DecidableEq S] in
theorem restrictModel {A:Atlas Base S} {G H:S→Prop} {w:ℕ} {f g:S→Word w}
    (h:Model A G f) (sub:∀s,H s→G s∧f s=g s):Model A H g:=by
  intro i;obtain ⟨P,hP⟩:=h i
  exact ⟨P,fun s hs hi=>(hP s (sub s hs).1 hi).trans (sub s hs).2⟩

omit [Nonempty S] in
theorem keepOn (A:Atlas Base S) {G:S→Prop} {p k a:ℕ} (hp:0<p) (hk:k≤p) {f:S→Word k}
    (h:Model A G f):Model (refine_ A binary SparseOrdering.dyadic two_ne a p) G f:=by
  choose Q hQ using h
  let g:S→Word k:=fun s=>reduce k ((Q (A.loc s)).eval (A.param s))
  have total:Model A (fun _=>True) g:=by
    intro i;exact ⟨Q i,fun s _ hi=>by simp only [g,hi]⟩
  apply restrictModel (SparseControlPhase.keep A hp hk g total)
  exact fun s hs=>⟨trivial,hQ _ s hs rfl⟩

omit [Nonempty S] in
theorem conditional (A:Atlas Base S) {c n p k a w:ℕ} (st:Stable A c) (hp:0<p) (hk:k≤p) (hw:k≤w)
    (obs:Fin n→S→Word c) (seen:∀j,Model A (fun _=>True) (obs j))
    (b:(Fin n→Word c)→ℕ) (cap:∀t,b t≤a) (f:∀t,S→Word (b t+w))
    (num:∀t,Model A (fun s=>readings obs s=t) (fun s=>narrow (Nat.add_le_add_left hw (b t)) (f t s)))
    (legal:∀s,2^(b (readings obs s))∣(f (readings obs s) s).val):
    Model (refine_ A binary SparseOrdering.dyadic two_ne a p) (fun _=>True)
      (fun s=>narrow hw (publicShift w (b (readings obs s)) (f (readings obs s) s))):=by
  apply SparseControlPhase.extra A hp hk
  intro i
  choose t ht using fun j=>SparseTag.fixed st le_rfl (seen j) i
  have same (s:Fiber A i):readings obs s.val=t:=funext (fun j=>ht j s.val trivial s.property)
  obtain ⟨P,hP⟩:=num t i
  refine ⟨b t,cap t,P,?_⟩
  intro x
  have h:=hP x.val (same x) x.property
  dsimp only at h
  have leg:2^(b t)∣(f t x.val).val:=(congrArg (fun u=>2^(b u)∣(f u x.val).val) (same x)).mp (legal x.val)
  have div_:(2:Base)^(b t)∣P.eval (A.param x.val):=by
    apply (word_divisible_iff k (b t) _).mp
    rw [h,EffectivePrecision.narrow_val,ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (pow_dvd_pow 2 (Nat.le_add_right (b t) k))).mpr leg
  obtain ⟨v,hv⟩:=div_;refine ⟨v,hv,?_⟩
  rw [←(scaled_word k (b t) v).2,←hv,h]
  exact (EffectivePrecision.narrow_shift hw (b t) (f t x.val)).symm.trans
    (congrArg (fun u=>narrow hw (publicShift w (b u) (f u x.val))) (same x)).symm

#print axioms conditional
end Paper7.SparsePhaseProgram
