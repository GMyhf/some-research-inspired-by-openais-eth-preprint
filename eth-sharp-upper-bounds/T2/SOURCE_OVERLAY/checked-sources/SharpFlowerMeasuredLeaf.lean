import SharpFlowerNativeTrace
import SharpFlowerNativeRoot

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open ETHSharpOuter.SparseDfs
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask)

theorem Linked.leaf_width {n k w : ℕ} {header : Word}
    {cost : Form (Fin n)→ℕ} {s y : LogicalState n k} {l : LeafEvent}
    (p : RuntimeNode.Linked header w cost s y (.inr l)) :
    l.add.width=w := by cases p; rfl

private theorem header_length {k : ℕ} (x : Legal (k:=k)) :
    x.header.length=2*x.vars+x.M+1 := by
  change (Fields.unary (tally x.vars).length++(tally x.vars++tally x.M)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  simp only [tally,List.length_replicate]
  omega

private theorem weight_transport {n m : ℕ} (eq : n=m) (F : Form (Fin n)) :
    weight (eq ▸ F) (fun _=>(1:ℕ))=weight F (fun _=>(1:ℕ)) := by
  cases eq
  rfl

/-- Transfer the *physical* leaf call into the corresponding indexed
event. D is a premise: this theorem does not synthesize any D output. -/
theorem certified_leaf_call {k : ℕ} (D : Decider) (d : Fin D.k)
    (leaf : ∀ x : Legal (k:=k), x.M=ETHSharpOuter.sourceParameter k x.vars →
      (∀ c H, ¬violation x.form x.M c H) → clean x.form →
      ∃ t W, FileCall.Returns D d (Fields.word (pair x.header x.canonical.vector))
        (Fields.word (mask (x.vars+1) (weight x.form (fun _=>(1:ℕ))))) t W)
    (v : Legal (k:=k)) (m : v.M=ETHSharpOuter.sourceParameter k v.vars)
    {l : LeafEvent} {s y : LogicalState v.vars k}
    (logic : RuntimeNode.Linked v.header (v.vars+1) (fun G=>weight G (fun _=>(1:ℕ))) s y (.inr l))
    (cert : CertifiedEvent v.vars k v.header (fun G=>weight G (fun _=>(1:ℕ))) (.inr l)) :
    ∃ t W, FileCall.Returns D d (Fields.word l.request) (Fields.word (mask l.add.width l.add.leaf)) t W := by
  obtain ⟨x,eq,terminal,clean_,same,req,val⟩:=cert
  have H := congrArg List.length same
  rw [header_length,header_length,eq] at H
  have m' : x.M=ETHSharpOuter.sourceParameter k x.vars := by rw [eq,←m];omega
  obtain ⟨t,W,ret⟩:=leaf x m' terminal clean_
  refine ⟨t,W,?_⟩
  have wEq : l.add.width=x.vars+1 :=
    (Linked.leaf_width logic).trans (congrArg (fun n=>n+1) eq.symm)
  have vEq : l.add.leaf=weight x.form (fun _=>(1:ℕ)) := val.trans (weight_transport eq x.form)
  rw [req,wEq,vEq]
  exact ret

#print axioms certified_leaf_call
end ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
