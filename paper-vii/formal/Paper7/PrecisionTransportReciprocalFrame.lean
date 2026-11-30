import Paper7.PrecisionTransportReciprocalRegisters
import Paper7.PrecisionTransportPublicFrame
import Paper7.NativeDfsFileArguments
import Paper7.NativeHermiteOriginalRow

/-! Materialize the unrounded numerator and denominator for a specific
reciprocal-jet coefficient by reading the actual grid file. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Reciprocal
open NativeHermiteMachine NativeHermiteMachine.Coefficients NativeHermiteMachine.Mesh NativeMesh
  NativeDfsSchedule.Point.Menu NativeBinary FinitePrecision HermiteEmitter
  WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
  NativeDfsControl NativeDfsControl.Files
open scoped Classical
theorem heights {a u M:ℕ} (z:Index a u M):
    let H:=h M u;let t:=z.1;let j:=z.2.val;let W:=bitWidth z
    2*(num t H j).natAbs<2^W ∧ 2*(den t H).natAbs<2^W:=by
  intro H t j W
  let Q:=2^(a+1);let L:=H*u;let ns:=atFin Q (orderAt a u H);let xs:=atFin Q (coord a);let i:=number t
  let m:=count H t;let radius:=heightExponent Q L a+1
  have n:ns i=m:=chosen_order H t
  have pos:0<m:=(Nat.zero_le _).trans_lt z.2.isLt
  have fit:radius+1≤W:=Nat.le_mul_of_pos_right (outputWidth Q L a) pos
  let zero__:Fin (ns i):=⟨0,n ▸ pos⟩
  have bound:((localExpr xs ns i 0).poly.coeff j).natAbs<2^radius:=coefficient_small xs ns i zero__ L a
    (fun v=>bounded_order a u H v.val) (fun v=>grid_height a v.val v.isLt) j (n ▸ z.2.isLt)
  obtain ⟨nval,_⟩:=grid t H j
  have worth:(num t H j).natAbs<2^radius:=by rw [←nval];exact bound
  have left_:2*(num t H j).natAbs<2^W:=by
    apply (Nat.mul_lt_mul_of_pos_left worth (by decide:0<2)).trans_le
    rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) fit
  let D:=HermiteInteger.den (ints a u) (count H) t
  have Dnz:D≠0:=by
    intro bad;have none:=nonzero (M:=M) t 0;apply none;change D*2^((a+1)*0)=0;rw [bad,zero_mul]
  have both:=NativeHermiteMachine.Mesh.pair_bound H t z.2
  change 2*_ < 2^W ∧ 2*(D^(m+1)).natAbs<2^W at both
  have abs:D.natAbs^m≤D.natAbs^(m+1):=Nat.pow_le_pow_right (Int.natAbs_pos.mpr Dnz) (Nat.le_succ _)
  have less: (den t H).natAbs≤(D^(m+1)).natAbs:=by
    change (D^m).natAbs≤_;rw [Int.natAbs_pow,Int.natAbs_pow];exact abs
  exact ⟨left_,(Nat.mul_le_mul_left 2 less).trans_lt both.2⟩
theorem raw_pair {α:Type} (src:α→Files.Word) (a u M:α→ℕ) (k:(b:α)→Index (a b) (u b) (M b))
    (mesh:Prints src (fun b=>Fields.bits (source_ (k b)))):
    Prints src (fun b=>let i:=k b;let H:=h (M b) (u b);let W:=bitWidth i
      encode W (num i.1 H i.2.val:FinitePrecision.Word W)++encode W (den i.1 H:FinitePrecision.Word W)):=by
  let Q:=fun b=>2^(a b+1);let H:=fun b=>h (M b) (u b);let L:=fun b=>H b*u b
  let n:=fun b=>orderAt (a b) (u b) (H b);let x:=fun b=>coord (a b);let i:=fun b=>number (k b).1
  let j:=fun b=>(k b).2.val;let m:=fun b=>count (H b) (k b).1
  let w:=fun b=>bitWidth (k b);let v:=fun b=>args (Q b) (L b) (i b).val (n b (i b).val) (j b) (a b)
  have eq_ (b):n b (i b).val=m b:=chosen_order (H b) (k b).1
  obtain ⟨D,o,f,C,d,clk,write⟩:=source_file
  have sheet:Prints src (fun b=>Fields.bits (Coefficients.source (Q b) (L b) (a b) (x b) (n b) (i b).val (j b))):=by
    apply mesh.raw clk;intro b
    exact congrArg Fields.bits (write (a b) (u b) (H b) (k b).1 (j b) ((Nat.zero_le _).trans_lt (k b).2.isLt))
  obtain ⟨A,p,g,S,e,clock1,num_⟩:=PermissionExposedSliceFile.ordinary readOut (by decide:6≤252) place precision
  obtain ⟨B,q,l,T,z,clock2,den_⟩:=PermissionExposedSliceFile.ordinary rowsOf (by decide:6≤252) denAt precision
  have data_ (b):
      let k_:=k b
      let src_:=Coefficients.source (Q b) (L b) (a b) (x b) (n b) (i b).val (j b)
      Fields.bits (g src_)=encode (w b) (num k_.1 (H b) (j b):FinitePrecision.Word (w b)) ∧
      Fields.bits (l src_)=encode (w b) (den k_.1 (H b):FinitePrecision.Word (w b)):=by
    let jj:Fin (n b (i b).val):=⟨j b,(eq_ b) ▸ (k b).2.isLt⟩
    let WW:=outputWidth (Q b) (L b) (a b)*n b (i b).val
    have ww:WW=w b:=congrArg (outputWidth (Q b) (L b) (a b)*·) (eq_ b)
    have actual:=words_at (Q b) (L b) (a b) (x b) (n b) (i b) jj (fun t _=>bounded_order _ _ _ t) (grid_height _)
    have g_:=grid (k b).1 (H b) (j b)
    have left_:Fields.bits (g (Coefficients.source (Q b) (L b) (a b) (x b) (n b) (i b).val (j b)))=
        encode WW (num (k b).1 (H b) (j b):FinitePrecision.Word WW):=
      ((num_ (v b) (words WW (Q b) (L b) (x b) (n b))).trans actual.1).trans (congrArg (fun k:ℤ=>encode WW (k:FinitePrecision.Word WW)) g_.1)
    have right_:Fields.bits (l (Coefficients.source (Q b) (L b) (a b) (x b) (n b) (i b).val (j b)))=
        encode WW (den (k b).1 (H b):FinitePrecision.Word WW):=
      ((den_ (v b) (words WW (Q b) (L b) (x b) (n b))).trans actual.2).trans (congrArg (fun k:ℤ=>encode WW (k:FinitePrecision.Word WW)) g_.2)
    rw [ww] at left_ right_;exact ⟨left_,right_⟩
  exact (sheet.raw clock1 (fun b=>(data_ b).1)).append (sheet.raw clock2 (fun b=>(data_ b).2))
end Paper7.NativeRow.PublicFile.Reciprocal
#print axioms Paper7.NativeRow.PublicFile.Reciprocal.raw_pair
