import Paper7.MainScalarGroups
import Paper7.MainVisitBound

/-! The complete source node as a polynomial arithmetic expression,
including every measurement word, touched set, signed correction and
group. Its coefficient compiler computes all truncated coordinates in a
single scalar graph. -/

namespace Paper7.MainScalar
open scoped BigOperators Polynomial
open Polynomial TreeDescent FiniteArithmetic MainGroups MainMeasurements MainScan MainReconstruction DefinitionalCNF
open MainVisits

variable {I K A B:Type} [CommRing K] [CommRing A] [CommRing B]

noncomputable def setSum {J:Type} (s:Finset J) (e:J→Expr K I) : Expr K I :=
  finiteSum (fun j:s => e j.val)

theorem setSum_eval {J:Type} (s:Finset J) (e:J→Expr K I) (f:K→+*A) (x:I→A) :
    (setSum s e).evalMap f x=∑j∈s,(e j).evalMap f x := by
  rw [setSum,finiteSum_map]
  exact Finset.sum_coe_sort s (fun j => (e j).evalMap f x)

theorem setSum_ops {J:Type} (s:Finset J) (e:J→Expr K I) :
    (setSum s e).ops=(∑j∈s,(e j).ops)+s.card := by
  rw [setSum,finiteSum_ops,Fintype.card_coe]
  exact congrArg (·+s.card) (Finset.sum_coe_sort s (fun j => (e j).ops))

theorem expr_comp (e:Expr K I) (f:K→+*A) (g:A→+*B) (x:I→A) :
    e.evalMap (g.comp f) (g∘x)=g (e.evalMap f x) := by
  induction e with
  | atom v => cases v <;> rfl
  | binary op a b ha hb => cases op <;> simp only [Expr.evalMap,Op.eval,ha,hb,map_add,map_mul]

variable {V:Type} [Fintype V] [DecidableEq V]

noncomputable def wordExpr (C0:CNF V) (L:Layout V (Fin C0.length)) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X])
    (t:ℚ) (E B0:Finset V) : Expr ℚ[X] (V×Bool) :=
  finiteSum (fun y => tupleExpr L.order (measure L.C L.D L.norm) (fixed L E) (groupExpr C0 L a t B0) y)

noncomputable def nodeExpr (C0:CNF V) (L:Layout V (Fin C0.length)) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X])
    (t:ℚ) (q:ℕ) : Expr ℚ[X] (V×Bool) :=
  setSum (Finset.univ.filter (fun E:Finset V => E.card≤q)) (fun E => setSum E.powerset (fun D =>
    .binary .mul (.atom (.inr (C ((-1:ℚ)^D.card)))) (wordExpr C0 L a t E (E\D))))

theorem word_eval [Algebra ℚ A] (C0:CNF V) (L:Layout V (Fin C0.length)) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X])
    (t:ℚ) (E B0:Finset V) (J:ℕ) (w:V×Bool→A) :
    (wordExpr C0 L a t E B0).evalMap ((takeJet J).comp (mapRingHom (algebraMap ℚ A))) (fun u => takeJet J (C (w u)))=
      MainReconstruction.run L J a t (MainCNF.factors C0) (fun v b => w (v,b)) E B0 := by
  simp only [wordExpr,finiteSum_map,tuple_eval,MainReconstruction.run]
  congr 1
  funext y
  congr 2
  funext g x
  change (groupExpr C0 L a t B0 g x).evalMap _ ((takeJet J)∘(fun u => C (w u)))=_
  rw [expr_comp,group_eval,jetGroup_eq]

theorem node_jet [Algebra ℚ A] (C0:CNF V) (L:Layout V (Fin C0.length)) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X])
    (t:ℚ) (q:ℕ) (w:V×Bool→A) :
    takeJet (q+1) ((nodeExpr C0 L a t q).evalMap (mapRingHom (algebraMap ℚ A)) (fun u => C (w u)))=
      node L q a t (MainCNF.factors C0) (fun v b => w (v,b)) := by
  rw [←expr_comp]
  simp only [nodeExpr,setSum_eval,Expr.evalMap,Op.eval,Wire.evalMap,Sum.elim_inr,map_pow,map_neg,map_one,node]
  apply Finset.sum_congr rfl
  intro E _
  apply Finset.sum_congr rfl
  intro D _
  exact congrArg (_ * ·) (word_eval C0 L a t E (E\D) (q+1) w)

theorem node_scalar [Algebra ℚ A] (C0:CNF V) (L:Layout V (Fin C0.length)) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X])
    (t:ℚ) (q:ℕ) (w:V×Bool→A) (j:Fin (q+1)) :
    (lower q (nodeExpr C0 L a t q)).evalMap (algebraMap ℚ A) w j=
      readJet (q+1) j (node L q a t (MainCNF.factors C0) (fun v b => w (v,b))) := by
  rw [←node_jet,read_take,lower_eval]

def wordCount {F:Type} (L:Layout V F) := (2*L.D+1)^(∑g,L.count g)

theorem word_ops (C0:CNF V) (L:Layout V (Fin C0.length)) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X])
    (t:ℚ) (E B0:Finset V) (d s:ℕ) (width:∀c∈C0,c.length≤d) (sizes:∀g,L.size g≤s) :
    (wordExpr C0 L a t E B0).ops≤wordCount L*
      (L.ng*(2^s*(s+C0.length*(d*(2*Fintype.card V+4)+3)+2)+1)+1) := by
  let H := s+C0.length*(d*(2*Fintype.card V+4)+3)+1
  have every (g) (x) : (groupExpr C0 L a t B0 g x).ops≤H := by
    apply (group_cost _ _ _ _ _ _ _ d width).trans
    dsimp [H]; have small := sizes g; omega
  have fsz (g:Fin L.ng) : Fintype.card (Finset (Fin (L.size g)))≤2^s := by
    simpa only [Fintype.card_finset,Fintype.card_fin] using Nat.pow_le_pow_right (by decide : 0<2) (sizes g)
  have each y := tuple_ops L.order (measure L.C L.D L.norm) (fixed L E) (groupExpr C0 L a t B0) y H (2^s) every fsz
  have bound := sum_bound _ _ each
  simp only [Words,measurement_card,Fintype.card_fin] at bound
  exact bound

theorem node_ops (C0:CNF V) (L:Layout V (Fin C0.length)) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X])
    (t:ℚ) (q d s:ℕ) (width:∀c∈C0,c.length≤d) (sizes:∀g,L.size g≤s) :
    (nodeExpr C0 L a t q).ops≤corrections (Fintype.card V) q*
      (wordCount L*(L.ng*(2^s*(s+C0.length*(d*(2*Fintype.card V+4)+3)+2)+1)+1)+3) := by
  let W := wordCount L*(L.ng*(2^s*(s+C0.length*(d*(2*Fintype.card V+4)+3)+2)+1)+1)
  let seen := Finset.univ.filter (fun E:Finset V => E.card≤q)
  let term (E D:Finset V) : Expr ℚ[X] (V×Bool) := .binary .mul (.atom (.inr (C ((-1:ℚ)^D.card)))) (wordExpr C0 L a t E (E\D))
  have pair (E D:Finset V) : (term E D).ops≤W+1 := by
    change 0+_+1≤_
    have h := word_ops C0 L a t E (E\D) d s width sizes
    simpa only [zero_add] using Nat.add_le_add_right h 1
  have atE (E:Finset V) : (setSum E.powerset (term E)).ops≤2^E.card*(W+2) := by
    rw [setSum_ops]
    have hs := Finset.sum_le_sum (s := E.powerset) (fun D _ => pair E D)
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_powerset] at hs ⊢
    nlinarith only [hs]
  have all := Finset.sum_le_sum (s := seen) (fun E _ => atE E)
  have one := Finset.sum_le_sum (s := seen) (fun E _ => Nat.one_le_pow E.card 2 (by decide))
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at one
  rw [←Finset.sum_mul] at all
  change (setSum seen (fun E => setSum E.powerset (term E))).ops≤_
  rw [setSum_ops]
  have actual : (∑E∈seen,2^E.card)=corrections (Fintype.card V) q := correction_count V q
  rw [actual] at one all
  change _≤corrections (Fintype.card V) q*(W+3)
  nlinarith only [all,one]

end Paper7.MainScalar

#print axioms Paper7.MainScalar.node_scalar
#print axioms Paper7.MainScalar.node_ops
