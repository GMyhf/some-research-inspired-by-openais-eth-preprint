import SharpFlowerLeafRenderer
import SharpFlowerMeasuredLeaf

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask)
open CanonicalStreamExact

def liveTag (x : BareRaw) : Bool := by
  classical exact decide (LeafBypass.Continue x)

def answer (x : BareRaw) : Word :=
  mask (x.vars+1) (weight (relabelRows x.rows) (fun _=>(1:ℕ)))

def tannerSource (x : BareRaw) : Word :=
  SharpUpper.Canonical.source x.vars (CanonicalSource.codesRows x)

private theorem rendered_eq (x : BareRaw) :
    rendered x=pair [liveTag x] (if liveTag x then tannerSource x else answer x) := by
  classical
  by_cases h:LeafBypass.Continue x
  · simp [rendered,liveTag,h,tannerSource]
  · simp [rendered,liveTag,h,answer,LeafBypass.direct_correct x h]

private theorem space_mono {D : Decider} {d : Fin D.k} {x y : Input} {t V W : ℕ}
    (r : FileCall.Returns D d x y t V) (h : V≤W) :
    FileCall.Returns D d x y t W := by
  refine ⟨r.1,r.2.1,r.2.2.1,?_⟩
  intro j hj i
  have span := r.2.2.2 j hj i
  obtain ⟨lo,hi⟩:=span
  constructor <;> omega
/-- Route from the real tagged renderer file. D receives only exact canonical
source on the live branch; direct solved masks are copied with a genuinely
charged printer. S and V track D on the actual live branch only. -/
theorem from_rendered (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a B b C c : ℕ,
      ∀ (x : BareRaw) (s V : ℕ),
        (liveTag x=true → FileCall.Returns D d (Fields.word (tannerSource x))
          (Fields.word (answer x)) s V) →
        let L := (rendered x).length+1
        let S := if liveTag x then s else B*L^b
        let W := if liveTag x then V else B*L^b
        ∃ t≤A*L^a+1+C*L^c+S,
          FileCall.Returns Z o (Fields.word (rendered x)) (Fields.word (answer x))
            t (max (A*L^a) (C*L^c+W)) := by
  let req (x : BareRaw) : Word := if liveTag x then tannerSource x else answer x
  have unpack : Prints rendered req := by
    have eq : rendered=(fun x=>pair [liveTag x] (req x)) := funext rendered_eq
    rw [eq]
    exact snd_ _ _
  have marker : Prints rendered (fun x=>liveTag x::req x) := by
    have e : rendered=(fun x=>pair [liveTag x] (req x)) := funext rendered_eq
    have p : Prints rendered (fun x=>[liveTag x]) := by
      rw [e]
      exact fst_ _ _
    exact p.append unpack
  obtain ⟨E,e,B,b,safe⟩:= (copy (α:=BareRaw) req).returns
  obtain ⟨Y,C,c,pick⟩:= marked ⟨E,e⟩ ⟨D,d⟩
  obtain ⟨Z,o,A,a,boot⟩:=forward marker Y.device Y.out
  refine ⟨Z,o,A,a,B,b,C,c,?_⟩
  intro x s V h
  dsimp only
  let S:=if liveTag x then s else B*((rendered x).length+1)^b
  let W:=if liveTag x then V else B*((rendered x).length+1)^b
  -- The branch selector's local parser only sees the unwrapped body.
  have leq : (req x).length+1≤(rendered x).length+1 := by
    rw [rendered_eq]
    change _≤(Fields.unary [liveTag x].length++([liveTag x]++req x)).length+1
    simp only [List.length_append,List.length_singleton]
    omega
  have r : ∃ T≤S, (if liveTag x then (⟨D,d⟩:Routine) else ⟨E,e⟩).takes
      (req x) (answer x) T W := by
    cases q : liveTag x with
    | false =>
      obtain ⟨T,hT,ret⟩:=safe x
      have cap : B*((req x).length+1)^b≤B*((rendered x).length+1)^b :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left leq _)
      refine ⟨T,by simpa only [S,q,if_false,Bool.false_eq_true] using hT.trans cap,?_⟩
      have z : req x=answer x := by simp [req,q]
      simpa only [q, W, if_false, Bool.false_eq_true, Routine.takes, z] using
        space_mono ret (hT.trans cap)
    | true =>
      refine ⟨s,by simp [S,q],?_⟩
      simpa [req,q,W,Routine.takes] using h q
  obtain ⟨T,hT,ret⟩:=r
  obtain ⟨u,hu,result⟩:=pick (liveTag x) (req x) (answer x) T W ret
  obtain ⟨v,hv,actual⟩:=boot x (Fields.word (answer x)) u _ result
  have cap : C*((req x).length+1)^c≤C*((rendered x).length+1)^c :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left leq _)
  refine ⟨v,?_,?_⟩
  · change u≤C*((req x).length+1)^c+T at hu
    change v≤A*((rendered x).length+1)^a+1+u at hv
    change v≤A*((rendered x).length+1)^a+1+C*((rendered x).length+1)^c+S
    omega
  · apply space_mono actual
    exact max_le_max le_rfl (Nat.add_le_add_right cap _)

/-- Full callback up to the canonical-source solver. The only non-polynomial
cost in this routing theorem is the real live call on the emitted input.
It remains parameterized by D, not by an oracle or a supplied output file. -/
theorem leaf_callback (k : ℕ) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ R : ResourcePoly, ∃ A a B b C c : ℕ,
      ∀ (x : Legal (k:=k)) (s V : ℕ),
        let norm := normalized x.leafDecode
        (liveTag norm=true → FileCall.Returns D d (Fields.word (tannerSource norm))
           (Fields.word (answer norm)) s V) →
        let input := x.leafDecode.input
        let L := (rendered norm).length+1
        let N := input.length+1
        let P := A*L^a+1+C*L^c
        let S := if liveTag norm then s else B*L^b
        let W := if liveTag norm then V else B*L^b
        ∃ t≤R.eval N+1+P+S,
          FileCall.Returns Z o (Fields.word input)
            (Fields.word (mask (x.vars+1) (weight x.form (fun _=>(1:ℕ)))))
            t (max (R.eval N) (max (A*L^a) (C*L^c+W))) := by
  obtain ⟨P⟩:=actual_poly k
  obtain ⟨Z,o,A,a,B,b,C,c,go⟩:=from_rendered D d
  refine ⟨call P.program.device P.program.out Z,slot P.program.out o,P.cap,A,a,B,b,C,c,?_⟩
  intro x s V
  dsimp only
  intro h
  let q := normalized x.leafDecode
  obtain ⟨u,hu,X,hX,first⟩:=P.runs x.leafDecode
  obtain ⟨v,hv,second⟩:=go q s V h
  obtain ⟨t,ht,result⟩:=FileCall.executed P.program.device P.program.out Z o
    (Fields.word x.leafDecode.input) (Fields.word (rendered q)) (Fields.word (answer q))
    u v X _ first second
  have ans : answer q=mask (x.vars+1) (weight x.form (fun _=>(1:ℕ))) := by
    have f : relabelRows q.rows=x.form := x.leafDecode_form
    unfold answer
    rw [f]
    rfl
  refine ⟨t,?_,?_⟩
  · change t≤P.cap.eval (x.leafDecode.input.length+1)+1+
      (A*((rendered q).length+1)^a+1+C*((rendered q).length+1)^c)+
      (if liveTag q then s else B*((rendered q).length+1)^b)
    omega
  · change FileCall.Returns _ _ _ (Fields.word (_)) _ _
    rw [←ans]
    apply space_mono result
    exact max_le_max hX le_rfl

#print axioms leaf_callback
#print axioms from_rendered
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer


