import Paper7.NativePacketWeightSource
import Paper7.NativeSourceProductRead

/-! The caller reads the exact original address of its current group,
including absent dependent labels, from the existing finite source bank. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeOriginalFilteredMoment
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

theorem coefficient_value (v:Fin 17→ℕ):coefficientsT.eval v=
    NativeSourceProduct.coefficientsAt (v 3) (v 5) (v 10) (v 7) (v 6) (v 8) (v 12):=by
  rw [coefficientsT,Family.Window.term_value,power_values]
  simp only [NativeSourceProduct.coefficientsT,NativeSourceProduct.exponentsT,NativeSourceProduct.symbolsT,
    NativeSourceProduct.flagT,Term.plus,Term.times_value,Term.eval,Bin.eval,
    NativeSourceProduct.coefficientsAt,NativeSourceProduct.exponentsAt,NativeSourceProduct.symbolsAt,NativeSourceProduct.flagsAt]
  rfl

theorem exponent_value (v:Fin 17→ℕ):exponentsT.eval v=
    NativeSourceProduct.exponentsAt (v 3) (v 5) (v 10)+v 7*v 6*v 8*v 11:=by
  simp only [exponentsT,Term.plus,Term.times_value,Term.eval,Bin.eval,
    Family.Window.term_value,power_values,NativeSourceProduct.exponentsT,
    NativeSourceProduct.symbolsT,NativeSourceProduct.flagT,
    NativeSourceProduct.exponentsAt,NativeSourceProduct.symbolsAt,NativeSourceProduct.flagsAt]
  rfl

theorem exponent_room (v:Fin 17→ℕ) (group:v 11<v 12):
    exponentsT.eval v+v 7*(v 8*v 6)≤ inputT.eval v:=by
  have h:=Nat.mul_le_mul_left (v 7*v 6*v 8) (show v 11+1≤v 12 by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  have prod:v 7*(v 8*v 6)=v 7*v 6*v 8:=by ring
  have ce:=coefficient_end v
  have ie:=(rooms v).1
  rw [coefficient_value] at ce
  rw [exponent_value,prod]
  unfold NativeSourceProduct.coefficientsAt at ce
  omega

theorem read_source (f:TruncatedProbeMenu.Base[X]) {n w ell a B d groups K N:ℕ}
    {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups) (β:Address s d K)
    (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g) (x:PBits L p g)
    (H groupWidth choiceWidth T:ℕ) (m:ℤ→Bool)
    (source:view m 0 (sourceT.eval (parameters w ell n a d N K H groupWidth g.val groups
      (L.rows p g) choiceWidth T))=
      NativeSourceProduct.sourceFile a N groupWidth H K (2^(d+1)) groups
        (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
        (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
        (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)):
    let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T
    view m 0 (N*(a+1)+N)=
      NativeMoment.indexFile (a+1) N (NativeMoment.natFile (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val))++
      NativeMoment.flagFile N (NativeMoment.boolFile (fun j=>x.2 (order j))) ∧
    view m (coefficientsT.eval v) ((n+1)*w)=NativeMoment.coefficientFile (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) ∧
    (∀(r:Tile d) (k:Fin K),view m (exponentsT.eval v+H*(r.val*K+k.val)) H=
      (BitStream.low H (dense β p g r k) []).reverse):=by
  let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T
  have source_:view m 0 (NativeSourceProduct.sourceEnd w n a N groupWidth H K (2^(d+1)) groups)=
      NativeSourceProduct.sourceFile a N groupWidth H K (2^(d+1)) groups
        (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
        (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
        (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f):=by
    simpa only [source_value] using source
  have sections:=NativeSourceProduct.read_sections a N groupWidth H K (2^(d+1)) groups
    (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
    (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) m source_
  refine ⟨sections.1,?_,?_⟩
  · dsimp only
    rw [coefficient_value]
    exact sections.2.1
  · intro r k
    have field_:=sections.2.2 g.val g.isLt r.val r.isLt k.val k.isLt
    simp only [NativeOriginalSourceProduct.denseNat,dif_pos g.isLt,dif_pos r.isLt,dif_pos k.isLt] at field_
    have at_:(exponentsT.eval v)+H*(r.val*K+k.val)=
        NativeSourceProduct.exponentsAt a N groupWidth+(H*K*2^(d+1))*g.val+(H*K)*r.val+H*k.val:=by
      rw [exponent_value]
      change NativeSourceProduct.exponentsAt a N groupWidth+H*K*2^(d+1)*g.val+H*(r.val*K+k.val)=_
      ring
    rw [at_]
    exact field_

#print axioms exponent_room
#print axioms read_source
end Paper7.NativePacketWeight
