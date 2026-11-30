import Paper7.MainUniformLabelMachine

/-! The four-slot table of the original MAIN layout. Its two classes
are the collision of a pair of incidence words and a variable-pair
collision at one time. The integer multipliers clear both common
normalizations in the original joint energy. -/
noncomputable section
namespace Paper7.MainUniform.Scope
open MainLayout MainConditional MainAverage Labels
open scoped BigOperators

structure Source where
  V : ℕ
  F : ℕ
  I : ℕ
  Q : ℕ
  r : ℕ
  b : ℕ
  w : ℕ
  sites : 0<I
  nodes : 0<Q
  groups : 0<r
  degree_ : 0<b+w
  var : Fin I→Fin V
  fac : Fin I→Fin F

namespace Source
theorem variable_pos (c:Source):0<c.V:=(Nat.zero_le _).trans_lt (c.var ⟨0,c.sites⟩).isLt
abbrev SKey (c:Source):=Keys (Fin c.V) (Fin c.F)
abbrev Test (c:Source):=Tests (Fin c.I) (Fin c.Q) (Fin c.V)
def vis (c:Source):ℕ:=c.I*c.I+c.Q*(c.V*c.V)
def words (c:Source):ℕ:=c.r^c.Q
def inc (c:Source):ℕ:=c.I*(c.b+c.w)
def grp (c:Source):ℕ:=c.Q*c.V
def bound (c:Source):ℕ:=max c.inc c.grp

def codes (c:Source):c.Test≃Fin c.vis:=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

def slots (c:Source):c.Test→Fin 4→c.SKey
  | .inl (i,j)=>![.inl (c.var i),.inl (c.var j),.inr (c.fac i),.inr (c.fac j)]
  | .inr (_,i,j)=>![.inl i,.inl j,.inl i,.inl j]

def digit (c:Source) (x:Fin c.words) (t:Fin c.Q):Fin c.r:=finFunctionFinEquiv.symm x t
def value (c:Source):c.Test→(Fin 4→Fin c.words)→ℕ
  | .inl _,y=>if y 0=y 1 ∧ y 2=y 3 then c.grp else 0
  | .inr (t,_,_),y=>if c.digit (y 0) t=c.digit (y 1) t then c.inc else 0

def db (c:Source):Labels.Table where
  keys:=c.V+c.F
  words:=c.words
  tests:=c.vis
  positive:=Nat.pow_pos c.groups
  key e i:=finSumFinEquiv (c.slots (c.codes.symm e) i)
  table e:=c.value (c.codes.symm e)
  cap:=c.bound
  cost_bound:=by
    intro e v
    rcases c.codes.symm e with ⟨i,j⟩|⟨t,i,j⟩
    · change (if _ then c.grp else 0)≤max c.inc c.grp
      split;exact le_max_right ..;exact Nat.zero_le _
    · change (if _ then c.inc else 0)≤max c.inc c.grp
      split;exact le_max_left ..;exact Nat.zero_le _
  tests_pos:=by
    have x:=Nat.mul_pos c.sites c.sites;dsimp only [vis];omega

def wordMap (c:Source):(Fin (c.V+c.F)→Fin c.words)≃(c.SKey→Fin c.Q→Fin c.r):=
  Equiv.arrowCongr finSumFinEquiv.symm finFunctionFinEquiv.symm
instance groupNZ (c:Source):NeZero c.r:=⟨c.groups.ne'⟩
instance timeNZ (c:Source):NeZero c.Q:=⟨c.nodes.ne'⟩
instance varsNZ (c:Source):NeZero c.V:=⟨c.variable_pos.ne'⟩
instance sitesNZ (c:Source):NeZero c.I:=⟨c.sites.ne'⟩

def term (c:Source) (e:c.Test):Term c.SKey (Fin c.Q→Fin c.r):=tests c.var c.fac c.b c.w e
def weight (c:Source) (a:Fin (c.V+c.F)→Fin c.words) (e:c.Test):ℚ:=
  (c.term e).eval (fun j=>c.wordMap a j.val)
def scale (c:Source):ℚ:=(c.inc:ℚ)*c.grp

theorem scale_pos (c:Source):0<c.scale:=by
  have i:=Nat.mul_pos c.sites c.degree_;have g:=Nat.mul_pos c.nodes c.variable_pos
  change 0<((c.I*(c.b+c.w):ℕ):ℚ)*((c.Q*c.V:ℕ):ℚ)
  exact mul_pos (by exact_mod_cast i) (by exact_mod_cast g)

theorem price (c:Source) (a:Fin (c.V+c.F)→Fin c.words) (e:c.Test):
    (c.db.term (c.codes e)).eval (fun k=>a k.val)=c.scale*c.weight a e:=by
  have di:(c.inc:ℚ)≠0:=by exact_mod_cast (Nat.mul_pos c.sites c.degree_).ne'
  have dg:(c.grp:ℚ)≠0:=by exact_mod_cast (Nat.mul_pos c.nodes c.variable_pos).ne'
  have match_ (i j:Fin c.words):(finFunctionFinEquiv.symm i:Fin c.Q→Fin c.r)=finFunctionFinEquiv.symm j ↔ i=j:=finFunctionFinEquiv.symm.injective.eq_iff
  rcases e with ⟨i,j⟩|⟨t,i,j⟩
  · change (c.value (c.codes.symm (c.codes (.inl (i,j))))
        (fun d=>a (finSumFinEquiv (c.slots (c.codes.symm (c.codes (.inl (i,j)))) d))):ℚ)=_
    rw [Equiv.symm_apply_apply]
    let A:=fun k:c.SKey=>a (finSumFinEquiv k)
    let prop:=A (.inl (c.var i))=A (.inl (c.var j)) ∧ A (.inr (c.fac i))=A (.inr (c.fac j))
    let orig:=((finFunctionFinEquiv.symm (A (.inl (c.var i))):Fin c.Q→Fin c.r)=finFunctionFinEquiv.symm (A (.inl (c.var j))) ∧
      (finFunctionFinEquiv.symm (A (.inr (c.fac i))):Fin c.Q→Fin c.r)=finFunctionFinEquiv.symm (A (.inr (c.fac j))))
    change ((if prop then c.grp else 0:ℕ):ℚ)=c.scale*(indicator orig/((Fintype.card (Fin c.I):ℚ)*(c.b+c.w:ℕ)))
    have orig_:orig↔prop:=and_congr (match_ _ _) (match_ _ _)
    have ind:indicator orig=indicator prop:=by
      by_cases h:prop
      · simp [indicator,h,orig_.mpr h]
      · have no:¬orig:=fun o=>h (orig_.mp o)
        simp only [indicator,if_neg h,if_neg no]
    rw [ind]
    simp only [Fintype.card_fin]
    have den:(c.I:ℚ)*(c.b+c.w:ℕ)=c.inc:=by simp [inc]
    rw [den]
    change ((if prop then c.grp else 0:ℕ):ℚ)=c.scale*(indicator prop/c.inc)
    by_cases h:prop
    · simp only [h,if_true,indicator];unfold scale;field_simp
    · simp [h,indicator]
  · change (c.value (c.codes.symm (c.codes (.inr (t,i,j))))
        (fun d=>a (finSumFinEquiv (c.slots (c.codes.symm (c.codes (.inr (t,i,j)))) d))):ℚ)=_
    rw [Equiv.symm_apply_apply]
    let prop:=c.digit (a (finSumFinEquiv (.inl i))) t=c.digit (a (finSumFinEquiv (.inl j))) t
    change ((if prop then c.inc else 0:ℕ):ℚ)=c.scale*(indicator prop/
      ((Fintype.card (Fin c.Q):ℚ)*Fintype.card (Fin c.V)))
    simp only [Fintype.card_fin]
    have den:(c.Q:ℚ)*c.V=c.grp:=by simp [grp]
    rw [den]
    by_cases h:prop
    · simp only [h,if_true,indicator];unfold scale;field_simp
    · simp [h,indicator]

end Source
end Paper7.MainUniform.Scope
#print axioms Paper7.MainUniform.Scope.Source.price
