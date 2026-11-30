import Paper7.EscapeSparseFold

/-! Interpret those very input and output bytes in any supplied finite free
dyadic coefficient presentation, including the one-coordinate base ring. -/
noncomputable section
namespace Paper7.EscapeSparse
open NativeDfsControl NativeDfsControl.Files MainUniform NativeBinary
open Multiply (Vec block)
open scoped BigOperators Classical

theorem block_at {d w:ℕ} (x:Vec d) (i:Fin d):
    ((block w x).drop (i.val*w)).take w=encode w (x i:FinitePrecision.Word w):=by
  let f:=Words.expansion x
  change ((Words.bank w d f).drop (i.val*w)).take w=_
  rw [Words.parts w d i.val f i.isLt,List.drop_left' (Words.size w i.val f),List.take_left' (encode_length _)]
  exact congrArg (fun z:ℤ=>encode w (z:FinitePrecision.Word w)) (Words.expanded x i)

theorem block_equal {d w:ℕ} (x y:Vec d):
    block w x=block w y ↔ ∀i,(x i:FinitePrecision.Word w)=(y i:FinitePrecision.Word w):=by
  constructor
  · intro eq i
    have h:=congrArg (fun bs:Files.Word=>(bs.drop (i.val*w)).take w) eq
    simp only [block_at] at h
    have read_:=congrArg (BitStream.readLow w) h
    simp only [encode,BitStream.low_inverse _ _ (ZMod.val_lt _) [],Option.some.injEq,Prod.mk.injEq,
      and_true] at read_
    exact (ZMod.natCast_zmod_val _).symm.trans ((congrArg (fun z:ℕ=>(z:FinitePrecision.Word w)) read_).trans (ZMod.natCast_zmod_val _))
  · intro eq
    apply congrArg (fun f:ℕ→Files.Word=>(List.range d).flatMap f)
    funext i
    by_cases h:i<d
    · simp only [Words.expansion,dif_pos h,eq]
    · simp only [Words.expansion,dif_neg h]

namespace Data
variable (p:Data) {A:Type} [CommRing A] [Algebra (FinitePrecision.Word p.w) A]
    (b:Module.Basis (Fin p.d) (FinitePrecision.Word p.w) A)

def Represents (u:Vec p.d) (x:A):Prop:=∀i,(u i:FinitePrecision.Word p.w)=b.repr x i

theorem exact_zero (i:Fin p.arcs) (x:A) (h:p.Represents b (p.weight i) x):p.live i=true ↔ x≠0:=by
  have zero_:block p.w (p.weight i)=block p.w (fun _:Fin p.d=>(0:ℤ)) ↔ x=0:=by
    rw [block_equal]
    constructor
    · intro same
      apply b.repr.injective
      ext j
      simpa only [map_zero,Finsupp.zero_apply,Int.cast_zero] using (h j).symm.trans (same j)
    · rintro rfl;intro j;simpa only [map_zero,Finsupp.zero_apply,Int.cast_zero] using h j
  simp only [live,decide_eq_true_eq,not_congr zero_]

def factors (X:Fin p.arcs→A) (r:ℕ):A:=
  if h:r<p.arcs then if p.present ⟨r,h⟩ then X ⟨r,h⟩ else 1 else 1

theorem stored (X:Fin p.arcs→A) (unit_:p.Represents b p.one 1) (weights:∀i,p.Represents b (p.weight i) (X i))
    (table:∀i j k,(p.T (Multiply.address k i j):FinitePrecision.Word p.w)=MainSupplied.constants b i j k) (t:ℕ):
    p.Represents b (p.acc t) (∏j∈Finset.range t,p.factors X j):=by
  induction t with
  | zero=>simpa only [acc,Finset.range_zero,Finset.prod_empty] using unit_
  | succ j ih=>
    rw [Finset.prod_range_succ]
    by_cases in_:j<p.arcs
    · by_cases live_:p.present ⟨j,in_⟩=true
      · simp only [acc,factors,dif_pos in_,if_pos live_]
        exact Multiply.semantic b p.T _ _ _ _ table ih (weights _)
      · simpa only [acc,factors,dif_pos in_,if_neg live_,mul_one] using ih
    · simpa only [acc,factors,dif_neg in_,mul_one] using ih

theorem original (x:Fin p.graph.n×Fin p.graph.n→A) (unit_:p.Represents b p.one 1)
    (weights:∀i,p.Represents b (p.weight i) (x (finProdFinEquiv.symm i)))
    (table:∀i j k,(p.T (Multiply.address k i j):FinitePrecision.Word p.w)=MainSupplied.constants b i j k)
    (sparse:(SparseHamiltonian.support (fun e:PermanentEncoding.Edge p.graph.edge=>x e.val)).card≤p.graph.n):
    p.Represents b p.output (HamiltonianPolynomial.polynomial p.graph.edge x):=by
  let X (i:Fin p.arcs):=x (finProdFinEquiv.symm i)
  have edges (i:Fin p.arcs):p.present i=supportGraph p.graph.edge x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2:=by
    unfold present supportGraph
    apply congrArg (p.graph.cells i && ·)
    exact Bool.eq_iff_iff.mpr ((p.exact_zero b i (X i) (weights i)).trans (by simp [X]))
  have grid:p.support_.edge=supportGraph p.graph.edge x:=by
    funext u v
    have h:=edges (finProdFinEquiv (u,v))
    change (p.graph.edge _ _ && p.live _)=_ at h
    simpa only [Equiv.symm_apply_apply] using h
  rw [←EscapeSparse.polynomial p.graph.edge p.root x sparse]
  by_cases pass:passes p.support_.edge p.root
  · have yes:passes (supportGraph p.graph.edge x) p.root:=grid ▸ pass
    rw [output,if_pos pass,numerical,if_pos yes]
    have result:=p.stored b X unit_ weights table p.arcs
    have prod_:(∏j∈Finset.range p.arcs,p.factors X j)=
        ∏e:Fin p.graph.n×Fin p.graph.n,if supportGraph p.graph.edge x e.1 e.2 then x e else 1:=by
      rw [←Fin.prod_univ_eq_prod_range]
      simp only [factors,dif_pos (Fin.isLt _),edges,X]
      exact (@finProdFinEquiv p.graph.n p.graph.n).symm.prod_comp
        (fun e=>if supportGraph p.graph.edge x e.1 e.2 then x e else 1)
    rw [prod_] at result;exact result
  · have no:¬passes (supportGraph p.graph.edge x) p.root:=grid ▸ pass
    rw [output,if_neg pass,numerical,if_neg no]
    intro j;simp

end Data
end Paper7.EscapeSparse
#print axioms Paper7.EscapeSparse.Data.original
