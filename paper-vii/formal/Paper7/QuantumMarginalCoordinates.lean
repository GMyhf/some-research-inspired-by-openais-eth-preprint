import Paper7.QuantumPortValues
import Paper7.QuantumSurdComparison
import Paper7.QuantumHTH
import Mathlib.Data.Fintype.Pi

/-! Integer ket and conjugate-bra numerators, with an arbitrary actual
output subset fixed. Reality forces the resulting four coefficients
to the original two signed integers over the common denominator 2^k. -/
noncomputable section
namespace Paper7.QuantumMarginal
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier QuantumCircuit
open scoped Classical BigOperators
def sum {I:Type} [Fintype I] (f:I→Word):Word:=sumWord (List.ofFn (fun j=>f ((Fintype.equivFin I).symm j)))
theorem val_sum {I:Type} [Fintype I] (f:I→Word):value (sum f)=∑i,value (f i):=by
  rw [sum,word_sum,List.map_ofFn,List.sum_ofFn];exact Equiv.sum_comp (Fintype.equivFin I).symm (fun i=>value (f i))
def numerator (gs:List (Gate n)) (x y:Basis n):Word:=sum (fixed gs (initial x) y)
theorem amp (gs:List (Gate n)) (x y:Basis n):amplitude gs x y=value (numerator gs x y)/scale^(denom gs):=by rw [numerator,val_sum,amplitude_]
def outcome (gs:List (Gate n)) (x y:Basis n):Word:=let a:=numerator gs x y;mul a (conj a)
theorem outcome_ (gs:List (Gate n)) (x y:Basis n):value (outcome gs x y)=(Complex.normSq (value (numerator gs x y)):ℂ):=by
  rw [outcome,value_mul,value_conj];exact Complex.mul_conj _
theorem den (k:ℕ):Complex.normSq (scale^k)=2^k:=by
  rw [map_pow];congr 1;unfold scale;rw [Complex.normSq_ofReal,←pow_two,root_sq]
def prob (gs:List (Gate n)) (x y:Basis n):ℝ:=Complex.normSq (amplitude gs x y)
theorem atomic (gs:List (Gate n)) (x y:Basis n):(value (outcome gs x y)).re=2^(denom gs)*prob gs x y:=by
  rw [outcome_,prob,amp,Complex.normSq_div,den,Complex.ofReal_re];field_simp
def allowed (J:Finset (Fin n)) (z y:Basis n):Prop:=∀i∈J,y i=z i
def projected (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):Word:=
  sum (fun y=>if allowed J z y then outcome gs x y else zero)
def marginal (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):ℝ:=∑y:Basis n,if allowed J z y then prob gs x y else 0
theorem real_ (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    value (projected gs x z J)=((2^(denom gs)*marginal gs x z J:ℝ):ℂ):=by
  have embed (f:Basis n→ℝ):((∑i,f i:ℝ):ℂ)=∑i,(f i:ℂ):=map_sum Complex.ofRealHom _ _
  rw [projected,val_sum,marginal,Finset.mul_sum,embed]
  apply Finset.sum_congr rfl;intro y _
  by_cases ok:allowed J z y
  · rw [if_pos ok,if_pos ok,outcome_,←atomic,outcome_,Complex.ofReal_re]
  · simp [ok]
def two (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):QuantumSurd.Pair:=
  let a:=projected gs x z J;⟨a.a,a.b⟩
theorem original (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    let a:=projected gs x z J
    a.c=0 ∧ a.d= -a.b ∧ marginal gs x z J=QuantumSurd.value (two gs x z J)/2^(denom gs):=by
  let a:=projected gs x z J;have h:=real_ gs x z J
  have ord:(value a).im=0:=by rw [h];rfl
  obtain ⟨c,d,expr⟩:=real_word a ord;refine ⟨c,d,?_⟩
  apply (eq_div_iff (by positivity: (2:ℝ)^(denom gs)≠0)).mpr
  rw [mul_comm,←Complex.ofReal_re (2^denom gs*marginal gs x z J),←h];exact expr
#print axioms original
end Paper7.QuantumMarginal
end
