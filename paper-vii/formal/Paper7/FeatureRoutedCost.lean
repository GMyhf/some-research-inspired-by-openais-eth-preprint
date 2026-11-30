import Paper7.FeatureRoutedCompiler

namespace Paper7.FeatureRoutedCompiler

open SharedCircuit TreeDescent FeatureMoments FeatureTables FiniteArithmetic FeatureProgram FeatureContexts
open FeatureCompiler (WidthAtMost)
open scoped BigOperators

def charge (r d w : ℕ) := 16*(r+1)*(d+1)^2*2^w

theorem edge_bound (r d w c : ℕ) (hc : c≤r) (hw : c≤w) :
    d*2^c*(c+2)≤2*(r+1)*(d+1)^2*2^w := by
  have hd : d≤(d+1)^2 := le_trans (Nat.le_succ d) (le_self_pow (by omega) (by decide))
  have he : 2^c≤2^w := Nat.pow_le_pow_right (by decide) hw
  calc
    _≤(d+1)^2*2^w*(2*(r+1)) := by gcongr; omega
    _=_ := by ring

theorem affine_bound (r d w c : ℕ) (hw : c≤w) :
    d*2^c*((2*d+1)*(2*r+3))≤6*(r+1)*(d+1)^2*2^w := by
  have he : 2^c≤2^w := Nat.pow_le_pow_right (by decide) hw
  calc
    _≤(d+1)*2^w*((2*(d+1))*(3*(r+1))) := by gcongr <;> omega
    _=_ := by ring

theorem route_bound (r d w c o : ℕ) (hw : c≤w) (ho : o≤r) :
    d^2*2^c*(o+3)≤3*(r+1)*(d+1)^2*2^w := by
  have he : 2^c≤2^w := Nat.pow_le_pow_right (by decide) hw
  calc
    _≤(d+1)^2*2^w*(3*(r+1)) := by gcongr <;> omega
    _=_ := by ring

theorem combine (r d w a b c : ℕ)
    (ha : a≤2*(r+1)*(d+1)^2*2^w) (hb : b≤2*(r+1)*(d+1)^2*2^w)
    (hc : c≤6*(r+1)*(d+1)^2*2^w) : a+b+c≤charge r d w := by
  calc
    _≤2*(r+1)*(d+1)^2*2^w+2*(r+1)*(d+1)^2*2^w+6*(r+1)*(d+1)^2*2^w :=
      Nat.add_le_add (Nat.add_le_add ha hb) hc
    _=10*((r+1)*(d+1)^2*2^w) := by ring
    _≤16*((r+1)*(d+1)^2*2^w) := Nat.mul_le_mul_right _ (by decide)
    _=charge r d w := by unfold charge; ring

theorem input_bound (r d w c : ℕ) (hw : c≤w) : 3*(d*2^c)≤charge r d w := by
  have hd : d≤(d+1)^2 := le_trans (Nat.le_succ d) (le_self_pow (by omega) (by decide))
  have he : 2^c≤2^w := Nat.pow_le_pow_right (by decide) hw
  calc
    _≤3*((d+1)^2*2^w) := by gcongr
    _≤(16*(r+1))*((d+1)^2*2^w) := Nat.mul_le_mul_right _ (by omega)
    _=charge r d w := by unfold charge; ring

theorem finish_bound (r d w c m : ℕ) (hc : c≤r) (hw : c≤w) (hm : m≤r) :
    2*m+2^c*(c+2)+1≤charge r d w := by
  have he : 2^c≤2^w := Nat.pow_le_pow_right (by decide) hw
  have hedge : 2^c*(c+2)≤2*(r+1)*2^w := by
    calc
      _≤2^w*(2*(r+1)) := Nat.mul_le_mul he (by omega)
      _=_ := by ring
  have hsmall : 2*r+1≤3*(r+1)*2^w := by
    calc
      _≤3*(r+1) := by omega
      _≤3*(r+1)*2^w := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos w)
  calc
    _≤5*(r+1)*2^w := by nlinarith only [hedge,hsmall,hm]
    _≤16*(r+1)*2^w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 5≤16))
    _≤(16*(r+1)*(d+1)^2)*2^w := Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0<d+1)))
    _=charge r d w := rfl

variable {B R : Type} [DecidableEq B] [Fintype B] [CommSemiring R] {d : ℕ}

theorem node_cost {n w : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (g : FeatureProgram.Gate B R d n) (h : GateData g) (C : Fin (n+1) → Finset B)
    (hV : Valid (erase (.push p g)) C) (hW : WidthAtMost (.push p g) C w) :
    (node p g h C).gates≤charge (Fintype.card B) d w := by
  cases g with
  | constant c => simp [node,FeatureCompiler.node,collect_ops,Expr.ops]
  | input i v =>
    change (FeatureCompiler.node p (.input i v) C).gates≤_
    rw [FeatureCompiler.node,collect_ops]
    calc
      _≤∑ _ : Fin d × Choice (C 0), 3 :=
        Finset.sum_le_sum fun z _ => FeatureNodeCircuit.inputExpr_cost _ i (C 0) _ z.2
      _=3*(d*2^(C 0).card) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
          choice_card,smul_eq_mul,mul_comm]
      _≤_ := input_bound _ _ _ _ (hW.context 0)
  | affine i k c A D =>
    have hL : C 0∩supports (erase p) i⊆C i.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 i
    have hR : C 0∩supports (erase p) k⊆C k.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 k
    apply (FeatureNodeCircuit.affine_cost (FeatureCompiler.pin (fun a => C a.succ))
      (supports (erase p) i) (supports (erase p) k) (C i.succ) (C k.succ) (C 0)
      hL hR (FeatureCompiler.table (fun a => C a.succ) i) (FeatureCompiler.table (fun a => C a.succ) k)
      c A D (Fintype.card B) (Finset.card_le_univ _)).trans
    exact combine _ _ _ _ _ _
      (edge_bound _ _ _ _ (Finset.card_le_univ _) (hW.context i.succ))
      (edge_bound _ _ _ _ (Finset.card_le_univ _) (hW.context k.succ))
      (affine_bound _ _ _ _ (hW.context 0))
  | bilinear i k T =>
    have hL : (C 0∩supports (erase p) i)∪(supports (erase p) i∩supports (erase p) k)⊆C i.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 i
    have hR : (C 0∩supports (erase p) k)∪(supports (erase p) i∩supports (erase p) k)⊆C k.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 k
    apply (FeatureRouting.node_cost (FeatureCompiler.pin (fun a => C a.succ))
      (supports (erase p) i) (supports (erase p) k) (C i.succ) (C k.succ) (C 0)
      hL hR (FeatureCompiler.table (fun a => C a.succ) i) (FeatureCompiler.table (fun a => C a.succ) k)
      h.val).trans
    apply combine _ _ _ _ _ _
      (edge_bound _ _ _ _ (Finset.card_le_univ _) (hW.context i.succ))
      (edge_bound _ _ _ _ (Finset.card_le_univ _) (hW.context k.succ))
    exact (route_bound _ _ _ _ _ (hW 0) (Finset.card_le_univ _)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 3≤6))))

theorem compile_cost {n w : ℕ} (p : Program (FeatureProgram.Gate B R d) n) (h : Data p)
    (C : Fin n → Finset B) (hV : Valid (erase p) C) (hW : WidthAtMost p C w) :
    (compile p h C).gates≤n*charge (Fintype.card B) d w := by
  induction p with
  | empty => simp [compile,Circuit.gates]
  | push p g ih =>
    have h1 := ih h.1 (fun a => C a.succ) hV.1 (fun a => hW a.succ)
    have h2 := node_cost p g h.2 C hV hW
    simp only [compile,extend,Circuit.gates,zero_add,add_zero]
    calc
      _≤_ := Nat.add_le_add h1 h2
      _=_ := by ring

theorem weighted_cost {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n) (h : Data p)
    (out : Fin n) (j : Fin d) :
    (weighted p h out j).gates≤16*(n+1)*(Fintype.card B+1)*(d+1)^2*2^(width (erase p)) := by
  have h1 := compile_cost p h (emptyContexts (erase p)) (emptyContexts_valid (erase p))
    (context_union_le_width (erase p))
  have h2 : (FeatureCompiler.finishExpr p (emptyContexts (erase p)) out j).ops≤
      charge (Fintype.card B) d (width (erase p)) := by
    simp only [FeatureCompiler.finishExpr,Expr.ops,taus_ops,edgeExpr_ops,Finset.sdiff_empty]
    exact finish_bound _ _ _ _ _ (Finset.card_le_univ _)
      (context_le_width (erase p) out) (Finset.card_le_univ _)
  simp only [weighted,Circuit.gates,Expr.compile_ops]
  calc
    _≤_ := Nat.add_le_add h1 h2
    _=_ := by unfold charge; ring

#print axioms node_cost
#print axioms compile_cost
#print axioms weighted_cost

end Paper7.FeatureRoutedCompiler
