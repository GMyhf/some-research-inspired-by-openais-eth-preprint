import Paper7.AlgebraPermissionSparseTag

/-! Common refinements for conditional scalar phases. On each active old
cell an exponent and an ordinary numerator are fixed; only divisibility on
that cell is used. The output may have a smaller requested precision than
the one budgeted for building the common atlas. -/
namespace Paper7.SparseControlPhase
open Finset Polynomial SparseRadix SparseAtlas SparseLeaf SparseTag SparseSchedule FinitePrecision PromisePrecision
open TruncatedProbeMenu (Base reduce)
variable {S:Type} [Fintype S] [Nonempty S] [DecidableEq S]
def two_ne:(2:Base)≠0:=by simpa using two_pow_ne_zero 1
noncomputable def base (z:S→Base) (c:ℕ):ℕ→List ℕ→Atlas Base S
 | _,[]=>tag (plain z) c
 | p,a::L=>tag (refine_ (base z c (p+a) L) binary SparseOrdering.dyadic two_ne a p) c

theorem stable (z:S→Base) (c p:ℕ) (L:List ℕ):Stable (base z c p L) c:=by
  cases L <;> exact SparseTag.stable _ _

theorem count (z:S→Base) (c p P:ℕ) (L:List ℕ) (budget:p+L.sum≤P):
    Fintype.card (base z c p L).Cells≤2^(c*(L.length+1))*bound 2 P L:=by
  induction L generalizing p with
  | nil=>simpa [base,plain,bound] using SparseTag.count (plain z) c
  | cons a L ih=>
    have old:=ih (p+a) (by simp only [List.sum_cons] at budget;omega)
    let A:=base z c (p+a) L
    let B:=refine_ A binary SparseOrdering.dyadic two_ne a p
    have one:Fintype.card B.Cells≤Fintype.card A.Cells*(1+2*a*(p+a)):=by
      simpa [B,mul_assoc,mul_left_comm] using SparseAtlas.count A binary SparseOrdering.dyadic two_ne a p
    have small:1+2*a*(p+a)≤1+2*a*P:=by gcongr;simp only [List.sum_cons] at budget;omega
    exact (SparseTag.count B c).trans ((Nat.mul_le_mul_right _ (one.trans (Nat.mul_le_mul old small))).trans_eq (by
      simp only [List.length_cons,bound,List.map_cons,List.prod_cons,show 2*(2-1)=2 by decide]
      rw [show c*(L.length+1+1)=c*(L.length+1)+c by ring,pow_add];ring))

variable (A:Atlas Base S) {a k p:ℕ}
omit [Nonempty S] in
theorem extra (hp:0<p) (width:k≤p) (g:S→Word k)
    (local_:∀i:A.Cells,∃b≤a,∃P:Base[X],∀x:Fiber A i,∃v:Base,
      P.eval (A.param x.val)=(2:Base)^b*v ∧ reduce k v=g x.val):
    Model (refine_ A binary SparseOrdering.dyadic two_ne a p) (fun _=>True) g:=by
  rintro ⟨i,w⟩
  obtain ⟨b,cap,P,legal⟩:=local_ i
  choose f hf hword using legal
  have source (s:Fiber A i):(2:Base)^(p+a)∣(2:Base)^b*f s-P.eval (parameter A i s):=by
    rw [show P.eval (parameter A i s)=(2:Base)^b*f s from hf s,sub_self];exact dvd_zero _
  obtain ⟨Q,res⟩:=SparseLeaf.quotient binary SparseOrdering.dyadic (parameter A i) two_ne cap hp f P source w
  refine ⟨Q,?_⟩
  intro s _ hs
  change next A binary SparseOrdering.dyadic a p s=Sigma.mk i w at hs
  have e:=congrArg Sigma.fst hs
  change A.loc s=i at e;subst i
  have inner:address binary SparseOrdering.dyadic (parameter A (A.loc s)) a _ ⟨s,rfl⟩=w:=eq_of_heq (Sigma.mk.inj hs).2
  have h:=((pow_dvd_pow (2:Base) width).trans (res ⟨s,rfl⟩ inner))
  have exact_:=(reduce_zero_iff k _).mpr h
  rw [map_sub,sub_eq_zero] at exact_
  exact exact_.symm.trans (hword ⟨s,rfl⟩)

omit [Nonempty S] in
theorem keep (hp:0<p) (hk:k≤p) (g:S→Word k) (h:Model A (fun _=>True) g):
    Model (refine_ A binary SparseOrdering.dyadic two_ne a p) (fun _=>True) g:=by
  apply extra A hp hk g
  intro i;obtain ⟨P,hP⟩:=h i
  exact ⟨0,Nat.zero_le _,P,fun x=>⟨_,by simp,hP x.val trivial x.property⟩⟩

omit [Nonempty S] in
theorem divide (hp:0<p) (hk:k≤p) {b w:ℕ} (cap:b≤a) (take_:k≤w) (f:S→Word (b+w))
    (h:Model A (fun _=>True) (fun s=>narrow (Nat.add_le_add_left take_ b) (f s)))
    (leg:∀s,2^b∣(f s).val):
    Model (refine_ A binary SparseOrdering.dyadic two_ne a p) (fun _=>True) (fun s=>narrow take_ (publicShift w b (f s))):=by
  apply extra A hp hk
  intro i;obtain ⟨P,hP⟩:=h i;refine ⟨b,cap,P,?_⟩
  intro x
  have eq_:=hP x.val trivial x.property
  dsimp only at eq_
  have hd:(2:Base)^b∣P.eval (A.param x.val):=by
    apply (word_divisible_iff k b _).mp
    rw [eq_,EffectivePrecision.narrow_val,ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (pow_dvd_pow 2 (Nat.le_add_right b k))).mpr (leg x.val)
  obtain ⟨v,hv⟩:=hd;refine ⟨v,hv,?_⟩
  rw [←(scaled_word k b v).2,←hv,eq_]
  exact (EffectivePrecision.narrow_shift take_ b (f x.val)).symm

#print axioms count
#print axioms extra
#print axioms divide
end Paper7.SparseControlPhase
