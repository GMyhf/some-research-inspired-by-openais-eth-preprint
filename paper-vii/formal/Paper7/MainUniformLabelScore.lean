import Paper7.MainLabelGenerator
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-! Integer comparisons for simultaneous conditional-expectation
label assignment. Every test has four physical slots. Repeated keys
take the same provisional value and unused slots supply the common
factor needed for the comparison. -/
noncomputable section
namespace Paper7.MainUniform.Labels
open MainAverage MainConditional
open scoped BigOperators

structure Instance where
  keys : ℕ
  words : ℕ
  tests : ℕ
  positive : 0<words
  key : Fin tests→Fin 4→Fin keys
  table : Fin tests→(Fin 4→Fin words)→ℕ

namespace Instance
def scope (c:Instance) (e:Fin c.tests):Finset (Fin c.keys):=Finset.univ.image (c.key e)
theorem in_scope (c:Instance) (e:Fin c.tests) (i:Fin 4):c.key e i∈c.scope e:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
def representative (c:Instance) (e:Fin c.tests) (k:Fin c.keys):Fin 4:=
  if c.key e 0=k then 0 else if c.key e 1=k then 1 else if c.key e 2=k then 2 else 3

theorem representative_key (c:Instance) (e:Fin c.tests) (k:Fin c.keys) (mem:k∈c.scope e):
    c.key e (c.representative e k)=k:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
  by_cases a:c.key e 0=c.key e i
  · rw [representative,if_pos a];exact a
  by_cases b:c.key e 1=c.key e i
  · rw [representative,if_neg a,if_pos b];exact b
  by_cases d:c.key e 2=c.key e i
  · rw [representative,if_neg a,if_neg b,if_pos d];exact d
  rw [representative,if_neg a,if_neg b,if_neg d]
  fin_cases i
  · exact (a rfl).elim
  · exact (b rfl).elim
  · exact (d rfl).elim
  · rfl

def embed (c:Instance) (e:Fin c.tests):(c.scope e)↪Fin 4 where
  toFun k:=c.representative e k.val
  inj' :=by
    intro j k h;apply Subtype.ext
    exact (c.representative_key e j.val j.property).symm.trans ((congrArg (c.key e) h).trans (c.representative_key e k.val k.property))

def term (c:Instance) (e:Fin c.tests):Term (Fin c.keys) (Fin c.words) where
  scope:=c.scope e
  eval p:=c.table e (fun i=>p ⟨c.key e i,c.in_scope e i⟩)

def member_ (c:Instance) (p:State (Fin c.keys) (Fin c.words)) (e:Fin c.tests) (sample:Fin 4→Fin c.words):
    Fin 4→Fin c.words:=fun i=>(p (c.key e i)).getD (sample (c.representative e (c.key e i)))

def row (c:Instance) (p:State (Fin c.keys) (Fin c.words)) (e:Fin c.tests):ℕ:=
  ∑x:Fin 4→Fin c.words,c.table e (c.member_ p e x)

def score (c:Instance) (p:State (Fin c.keys) (Fin c.words)):ℕ:=∑e,c.row p e

theorem restricted_mean {A B K:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype K] [Nonempty K]
    (e:A↪B) (f:(A→K)→ℚ):mean (fun x:B→K=>f (x∘e))=mean f:=by
  classical
  let S:=Set.range e
  let sub:=Equiv.ofInjective e e.injective
  let partition:=Equiv.piEquivPiSubtypeProd (fun j=>j∈S) (fun _=>K)
  let left:((j:S)→K)≃(A→K):=Equiv.arrowCongr sub.symm (Equiv.refl K)
  let both: (B→K)≃((A→K)×({j:B // j∉S}→K)):=partition.trans (Equiv.prodCongr left (Equiv.refl _))
  let weight:((A→K)×({j:B // j∉S}→K))→ℚ:=fun pair=>f pair.1
  have match_ (x:B→K):f (x∘e)=weight (both x):=rfl
  simp_rw [match_]
  rw [mean_equiv both weight,mean_prod]
  simp only [weight,mean_const]

theorem row_value (c:Instance) (p:State (Fin c.keys) (Fin c.words)) (e:Fin c.tests):
    (c.row p e:ℚ)/(c.words^4:ℕ)=(c.term e).conditional p:=by
  letI:Nonempty (Fin c.words):=⟨⟨0,c.positive⟩⟩
  let f:=fun y:(c.scope e)→Fin c.words=>(c.term e).eval (overlay p _ y)
  change _=mean f
  rw [←restricted_mean (c.embed e) f]
  simp only [mean,row,Nat.cast_sum,Fintype.card_fun,Fintype.card_fin]
  rfl

theorem score_value (c:Instance) (p:State (Fin c.keys) (Fin c.words)):
    (c.score p:ℚ)/(c.words^4:ℕ)=cost c.term p:=by
  simp only [score,Nat.cast_sum,Finset.sum_div,row_value,cost]

theorem score_le (c:Instance) (p q:State (Fin c.keys) (Fin c.words)):
    c.score p≤c.score q ↔ cost c.term p≤cost c.term q:=by
  rw [←c.score_value,←c.score_value]
  have h:(0:ℚ)<(c.words^4:ℕ):=by exact_mod_cast Nat.pow_pos c.positive
  rw [div_le_div_iff_of_pos_right h]
  exact_mod_cast Iff.rfl

end Instance
end Paper7.MainUniform.Labels
#print axioms Paper7.MainUniform.Labels.Instance.row_value
#print axioms Paper7.MainUniform.Labels.Instance.score_le
