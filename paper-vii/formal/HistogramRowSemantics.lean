import ChronologicalEndToEndCloseout
import Paper7.NativeDfsRootBaseRing
import HistogramFastHeaderCore
import HistogramEntryFile
import HistogramSemiring

/-! Actual source-order rows for the single low-precision histogram call.
No decoding or equality of decoded counts is used. The isolated scale row
is one in this call: the public padding is reinserted in `reconstruct`. -/
noncomputable section
namespace Paper7.DiagonalClockAudit.HistogramRowSemantics
open DiagonalCompose DiagonalCompose.MeasuredEdges DiagonalCompose.MeasuredEdges.ChronologyPhysical
open DiagonalCompose.ChronologicalConcrete
open DefinitionalCNF CNFCloning SourceFormula CNFPortNetwork NativeDfsActive.Direct
open NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsNetwork.PortWords
open OrdinaryMenuProbe.SlotSpins PermissionUniversalSoft PermissionDiagonalOrder MainReconstruction
open scoped BigOperators Polynomial Classical
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

def ok (q : SignedThree) (v : Nat) (bits : List Bool) : Bool :=
  let j := (publicSourceJob q).1
  if RowSelector.right j v then true else
  if RowSelector.activity j v then Dispatch.clauseOK bits (RowSelector.signList j v)
  else Dispatch.variableOK bits

def power (B : Nat) (q : SignedThree) (v : Nat) (bits : List Bool) : Nat :=
  let j := (publicSourceJob q).1
  if RowSelector.right j v && RowSelector.activity j v
    then B^(DiagonalHistogram.kind (spin bits 0) (spin bits 1)).val else 0

def entry (q : SignedThree) (w B : Nat) (v : Fin (vc q+hc q)) (bits : List Bool)
    (i : Nat) : FinitePrecision.Word w :=
  HistogramEntryFile.coeff w (power B q v.val bits) i (ok q v.val bits)

/-- A true flag places precisely one unit at the indicated polynomial
coordinate. A false flag places zero at every coordinate. -/
theorem spike (w l k : Nat) (f : Bool) (fit : k<l) :
    RootWord.input w l (fun i=>HistogramEntryFile.coeff w k i f) =
      if f then takeJet l ((Polynomial.X : Polynomial (FinitePrecision.Word w))^k) else 0 := by
  have oneval : (1 : FinitePrecision.Word 1).val=1 := by decide
  have unit (f : Bool) (i : Nat) : HistogramEntryFile.coeff w k i f =
        if f && decide (i=k) then 1 else 0 := by
      cases f <;> by_cases hi : i=k <;>
        simp only [HistogramEntryFile.coeff,NativeDfsExtension.literal,hi,decide_true,decide_false,Bool.false_and,Bool.true_and,
        Bool.false_eq_true,if_false,if_true,oneval,ZMod.val_zero,Nat.cast_one,Nat.cast_zero]
  cases f with
  | false =>
    simp only [RootWord.input,JetEntrances.representative,unit,Bool.false_and,
      Bool.false_eq_true,if_false,Polynomial.monomial_zero_right,Finset.sum_const_zero,map_zero]
  | true =>
    rw [if_pos (by decide : true=true),RootWord.input]
    apply congrArg (takeJet l)
    unfold JetEntrances.representative
    rw [Finset.sum_eq_single (⟨k,fit⟩:Fin l)]
    · simp [unit,Polynomial.monomial_one_right_eq_X_pow]
    · intro j _ ne
      have nj : j.val≠k := fun eq_=>ne (Fin.ext eq_)
      simp [unit,nj]
    · simp

abbrev layout (q : SignedThree) (p H dt : Nat) (full : Bool) :=
  ChronologicalWire.canonical p H dt full q

def sigma (q : SignedThree) (s : Fin (ec q)→Bool) : DiagonalHistogram.Spin (Position (concrete q)) :=
  fun e => s ((ChronologicalWire.wire q).symm e)

/-- Every chronological carrier occurs, even for variables not appearing
in the input CNF. Its actual finite port list is therefore nonempty. -/
theorem variable_star_pos (q : SignedThree) (p H dt : Nat) (full : Bool)
    (v : Carrier q) : 0<(layout q p H dt full).var_size v := by
  obtain ⟨z,hz⟩ := every_copy_used q v
  let i := ((layout q p H dt full).var_ports v).symm ⟨z,hz⟩
  exact (Nat.zero_le i.val).trans_lt i.isLt

theorem left_value (q : SignedThree) (p H dt B : Nat) (full : Bool)
    (s : Fin (ec q)→Bool) (i : Fin (vc q)) :
    let bits := orderedPorts (xcoord q) i s
    let z := sigma q s
    power B q i.val bits=0 ∧
      (if ok q i.val bits then (1:ℤ) else 0) =
      physicalTable (concrete q) (fun _ _=>(1:ℤ)) ((layout q p H dt full).left i)
        (fun e => z e.val) := by
  let cert := layout q p H dt full
  have tags := left_selector q i
  have powzero : ∀ b, power B q i.val b=0 := by
    intro b; simp [power,tags.1]
  refine ⟨powzero _,?_⟩
  change (if ok q i.val (orderedPorts (xcoord q) i s) then (1:ℤ) else 0) = _
  obtain ⟨u,rfl⟩ := cert.left.symm.surjective i
  cases u with
  | inl v =>
    let i := cert.left.symm (.inl v)
    have tags := left_selector q i
    have idx := ChronologicalWire.left_index q i
    change i.val=(match cert.left i with | .inl a=>a.val | .inr c=>K q+c.val) at idx
    have ci : cert.left i=.inl v := cert.left.apply_symm_apply _
    rw [ci] at idx
    have outside : ¬ (K q ≤ i.val) := Nat.not_le.mpr (by rw [idx]; exact v.isLt)
    have use := OrderedSemantics.equality_by_ports (concrete q) v (cert.var_size v) (cert.var_ports v)
         (fun e=>sigma q s (e.val,false))
    have size := variable_star_pos q p H dt full v
    change 0<cert.var_size v at size
    have ne : (List.ofFn (fun k : Fin (cert.var_size v) =>
         sigma q s (((cert.var_ports v) k).val,false))).isEmpty=false := by
      apply Bool.eq_false_iff.mpr
      intro he
      have h0 := List.isEmpty_iff_length_eq_zero.mp he
      rw [List.length_ofFn] at h0
      omega
    change (if ok q i.val (orderedPorts (xcoord q) i s) then (1:ℤ) else 0) =
      physicalTable (concrete q) (fun _ _=>(1:ℤ)) (cert.left i) _
    rw [ci]
    simp only [physicalTable]
    rw [use]
    change (if ok q i.val (orderedPorts (xcoord q) (cert.left.symm (.inl v)) s) then (1:ℤ) else 0)=_
    have rowBits : orderedPorts (xcoord q) (cert.left.symm (.inl v)) s =
        List.ofFn (fun k : Fin (cert.var_size v) => sigma q s (((cert.var_ports v) k).val,false)) :=
      cert.var_bits s v
    rw [rowBits]
    simp only [ok,tags.1,tags.2,decide_eq_false outside,Bool.false_eq_true,if_false,ne]
  | inr c =>
    let i := cert.left.symm (.inr c)
    have tags := left_selector q i
    have idx := ChronologicalWire.left_index q i
    change i.val=(match cert.left i with | .inl a=>a.val | .inr a=>K q+a.val) at idx
    have ci : cert.left i=.inr c := cert.left.apply_symm_apply _
    rw [ci] at idx
    change i.val=K q+c.val at idx
    have ge : K q ≤ i.val := by omega
    have signs : RowSelector.signList (publicSourceJob q).1 i.val=(concrete q)[c].map Prod.snd := by
      rw [idx]; exact concrete_selector_signs q c
    have use := OrderedSemantics.clause_by_ports (concrete q) c
      (fun e=>sigma q s (e.val,true))
    change (if ok q i.val (orderedPorts (xcoord q) i s) then (1:ℤ) else 0) =
      physicalTable (concrete q) (fun _ _=>(1:ℤ)) (cert.left i) _
    rw [ci]
    simp only [physicalTable]
    rw [use]
    change (if ok q i.val (orderedPorts (xcoord q) (cert.left.symm (.inr c)) s) then (1:ℤ) else 0)=_
    have rowBits : orderedPorts (xcoord q) (cert.left.symm (.inr c)) s =
        List.ofFn (fun k : Fin (concrete q)[c].length => sigma q s (⟨c,k⟩,true)) :=
      cert.clause_bits s c
    rw [rowBits]
    simp only [ok,tags.1,tags.2,decide_eq_true ge,signs,Bool.false_eq_true,if_false,if_true]

/-- The two spins are read in their actual order; the first is the false
end, the second the true end.  No physical edge points to the scale row. -/
theorem right_value (q : SignedThree) (p H dt B : Nat) (full : Bool)
    (s : Fin (ec q)→Bool) (i : Fin (hc q)) :
    let b:=orderedPorts (ycoord q) i s
    ok q (vc q+i.val) b=true ∧
      power B q (vc q+i.val) b=
        match (layout q p H dt full).right i with
        | .inl _=>0
        | .inr e=>B^(DiagonalHistogram.tag (sigma q s) e).val := by
  let cert := layout q p H dt full
  have tags := right_selector q i
  refine ⟨by simp [ok,tags.1],?_⟩
  obtain ⟨a,rfl⟩ := cert.right.symm.surjective i
  cases a with
  | inl a =>
    cases a
    let i := cert.right.symm (.inl ())
    have ci : cert.right i=.inl () := cert.right.apply_symm_apply _
    have zero := (ChronologicalWire.right_zero q i).mp ci
    have tags := right_selector q i
    change power B q (vc q+i.val) _=(match cert.right i with | .inl _ => 0 | .inr e => B^(DiagonalHistogram.tag (sigma q s) e).val)
    rw [ci]
    have inactive : RowSelector.activity (publicSourceJob q).1 (vc q+i.val)=false := by
      rw [tags.2,zero]
      decide
    simp only [power,inactive,Bool.and_false,Bool.false_eq_true,if_false]
  | inr e =>
    let i := cert.right.symm (.inr e)
    have ci : cert.right i=.inr e := cert.right.apply_symm_apply _
    have pos : 0 < i.val := by
      by_contra h
      have cf := (ChronologicalWire.right_zero q i).mpr (by omega)
      have cb : cert.right i=.inl () := cf
      rw [ci] at cb; contradiction
    have tags := right_selector q i
    change power B q (vc q+i.val) (orderedPorts (ycoord q) (cert.right.symm (.inr e)) s)=
      (match cert.right i with | .inl _ => 0 | .inr e => B^(DiagonalHistogram.tag (sigma q s) e).val)
    have rowBits : orderedPorts (ycoord q) (cert.right.symm (.inr e)) s =
        [sigma q s (e,false), sigma q s (e,true)] :=
      cert.matrix_bits s e
    rw [ci,rowBits]
    simp [power,tags.1,tags.2,pos,DiagonalHistogram.tag,spin,sigma,cert,layout,ChronologicalWire.canonical]



/-- The actual joint jet job, with abstract precision/radix for the purpose
of avoiding transports between the two ways of counting the chronological
incidences. Its physical specialization below uses the measured header. -/
def rowsJob (q : SignedThree) (p H dt s δ w B : Nat) (full : Bool) : Problem :=
  let g := graph p H dt full q
  ⟨{g with s:=s,delta:=δ,p:=w,ell:=B^4},entry q w B⟩

def symbols (q : SignedThree) := Fintype.card (Position (concrete q))

theorem edge_count (q : SignedThree) : ec q = 2*symbols q := by
  change ec q = 2*Fintype.card (Position (concrete q))
  rw [PermissionDiagonalOrder.measured,(shapes q).2]
  unfold ec K
  omega

def leftMap (w l : Nat) : ℤ →+* Jet (FinitePrecision.Word w) l :=
  (takeJet l).comp (Polynomial.C.comp (Int.castRingHom (FinitePrecision.Word w)))

/-- Direct base-ring contraction on the actual rows, before any extraction of
coefficients.  The right identity row contributes no symbol. -/
theorem original_soft (q : SignedThree) (p H dt s δ w B : Nat) (full : Bool) (bpos : 1<B) :
    (rowsJob q p H dt s δ w B full).original =
      soft (fun z => leftMap w (B^4) (formula (concrete q) z)) (fun a b =>
        takeJet (B^4) ((Polynomial.X : Polynomial (FinitePrecision.Word w))^
          (B^(DiagonalHistogram.kind a b).val))) := by
  let h:=rowsJob q p H dt s δ w B full
  let cert:=layout q p H dt full
  let φ:=leftMap w (B^4)
  let wmap:=cert.wire.arrowCongr (Equiv.refl Bool)
  let Q:=fun a b => takeJet (B^4) ((Polynomial.X : Polynomial (FinitePrecision.Word w))^
          (B^(DiagonalHistogram.kind a b).val))
  have one_ : 0<B^4 := Nat.pow_pos (by omega)
  have fit (a b : Bool) : B^(DiagonalHistogram.kind a b).val<B^4 :=
    Nat.pow_lt_pow_right bpos (DiagonalHistogram.kind a b).isLt
  change NativeNetwork.contraction (fromPorts h.g.x h.g.y _ _)=_
  unfold NativeNetwork.contraction soft
  refine @Fintype.sum_equiv _ _ (Jet (FinitePrecision.Word w) (B^4)) ?_ ?_ _ wmap _ _ ?_
  intro x
  let z := sigma q x
  apply congrArg₂ (·*·)
  · change (∏i:Fin (vc q), h.originalEntry (Fin.castAdd h.g.H i)
        (portTable h.g.x i (fun e=>x e.val))) = φ (∏v,physicalTable (concrete q)
           (fun _ _=>(1:ℤ)) v (fun e=>z e.val))
    rw [map_prod]
    refine @Fintype.prod_equiv _ _ (Jet (FinitePrecision.Word w) (B^4)) ?_ ?_ _ cert.left _ _ ?_
    intro i
    rw [port_table]
    let bits:=orderedPorts (xcoord q) i x
    have law:=left_value q p H dt B full x i
    change RootWord.input w (B^4) (fun j=>HistogramEntryFile.coeff w (power B q i.val bits)
      j (ok q i.val bits)) = φ (physicalTable (concrete q) (fun _ _=>(1:ℤ)) (cert.left i) _)
    rw [law.1,spike w (B^4) 0 _ one_,←law.2]
    by_cases a : ok q i.val (orderedPorts (xcoord q) i x) = true <;> simp [bits,a]
  · change (∏i:Fin (hc q),h.originalEntry (Fin.natAdd h.g.V i)
        (portTable h.g.y i (fun e=>x e.val))) = ∏e:Position (concrete q),Q (z (e,false)) (z (e,true))
    let f:Unit ⊕ Position (concrete q) → Jet (FinitePrecision.Word w) (B^4) :=
      fun a=> match a with | .inl _=>1 | .inr e=> Q (z (e,false)) (z (e,true))
    have all_ : (∏ a,f a) = ∏e:Position (concrete q), Q (z (e,false)) (z (e,true)) := by
      rw [Fintype.prod_sum_type]
      simp [f]
    rw [←all_]
    refine @Fintype.prod_equiv _ _ (Jet (FinitePrecision.Word w) (B^4)) ?_ ?_ _ cert.right _ _ ?_
    intro i
    rw [port_table]
    let b:=orderedPorts (ycoord q) i x
    have law:=right_value q p H dt B full x i
    change RootWord.input w (B^4) (fun j=>HistogramEntryFile.coeff w (power B q (vc q+i.val) b)
      j (ok q (vc q+i.val) b)) = f (cert.right i)
    rw [law.1,law.2]
    rcases ci:cert.right i with u|e
    · simp [f,spike w (B^4) 0 true one_]
    · change RootWord.input w (B^4) (fun j=>HistogramEntryFile.coeff w
          (B^(DiagonalHistogram.kind (z (e,false)) (z (e,true))).val) j true) = _
      simpa only [if_true] using spike w (B^4) _ true (fit (z (e,false)) (z (e,true)))

def histBytes (q : SignedThree) : List Bool :=
  let n:=symbols q
  PermissionCoordinateInput.words (DiagonalHistogram.lowWidth n) (DiagonalHistogram.jetLength n)
    (fun i => if hi : i<DiagonalHistogram.jetLength n
      then DiagonalHistogram.histFile (formula (concrete q)) ⟨i,hi⟩ else 0)

theorem scheduled_histogram_answer (q : SignedThree) (p H dt s δ w B : Nat) (full : Bool)
    (width : w=DiagonalHistogram.lowWidth (symbols q)) (rad : B=symbols q+2) :
    (rowsJob q p H dt s δ w B full).answer=histBytes q := by
  subst w
  subst B
  let W:=formula (concrete q)
  let n:=symbols q
  let h:=rowsJob q p H dt s δ (DiagonalHistogram.lowWidth n) (n+2) full
  have val_ : h.original=DiagonalHistogram.jetAnswer W :=
    original_soft q p H dt s δ _ _ full (by omega)
  change h.answer=_
  rw [h.original_answer]
  apply List.flatMap_congr
  intro i hi
  have fit : i<DiagonalHistogram.jetLength n := List.mem_range.mp hi
  apply congrArg (NativeBinary.encode (DiagonalHistogram.lowWidth n))
  change AlgebraCapacity.quotientCoeff (Polynomial.monic_X_pow (DiagonalHistogram.jetLength n)) i h.original=
    if hi' : i<DiagonalHistogram.jetLength n then DiagonalHistogram.histFile W ⟨i,hi'⟩ else 0
  rw [dif_pos fit,val_]
  exact DiagonalHistogram.jetAnswer_file W ⟨i,fit⟩

theorem native_histogram_answer (q : SignedThree) (p H dt : Nat) (full : Bool) :
    let h:=exactProblem p H dt full q
    (HistogramFastHeader.native h (entry q (HistogramFastHeader.width h)
        (HistogramFastHeader.radix h))).answer = histBytes q := by
  let h:=exactProblem p H dt full q
  exact scheduled_histogram_answer q p H dt (max 1 h.g.E) (ChronologyFastHeader.positiveDegree h)
      (ec q+2) (ec q/2+2) full (by change ec q+2=2*symbols q+2; rw [edge_count])
      (by rw [edge_count];omega)

#print axioms original_soft
#print axioms scheduled_histogram_answer
#print axioms native_histogram_answer

#print axioms spike
#print axioms variable_star_pos
#print axioms left_value
#print axioms right_value
end Paper7.DiagonalClockAudit.HistogramRowSemantics
