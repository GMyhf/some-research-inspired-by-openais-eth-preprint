import Paper7.AlgebraPermissionCoordinateUnit
import Paper7.AlgebraJet
import Paper7.FinitePrecisionPromiseBase

/-! The combined residual kernel is derived from the actual two-power
quotient and truncated-jet constant map, before invoking Newton. -/
namespace Paper7.PermissionCoordinateResidue
open scoped Polynomial
open AlgebraCapacity FinitePrecision NativeWords PermissionCoordinateUnit
variable {A K:Type} [CommRing A] [Field K] [Fintype K] (φ:A→+*K)
noncomputable def wordMap (w:ℕ) (hw:0<w) (two:φ 2=0):NativeWords.Word A w→+*K:=
  Ideal.Quotient.lift _ φ (by
    intro x hx;obtain ⟨b,rfl⟩:=Ideal.mem_span_singleton.mp hx
    rw [map_mul,map_pow,two,zero_pow (Nat.ne_of_gt hw),zero_mul])

omit [Fintype K] in
theorem wordMap_mk (w:ℕ) (hw:0<w) (two:φ 2=0) (x:A):
    wordMap φ w hw two (NativeWords.reduce A w x)=φ x:=rfl

omit [Fintype K] in
theorem word_kernel (w:ℕ) (hw:0<w) (two:φ 2=0) (kernel:∀a:A,φ a=0 → (2:A)∣a)
    (x:NativeWords.Word A w) (h:wordMap φ w hw two x=0):(2:NativeWords.Word A w)∣x:=by
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩:=kernel a h
  exact ⟨NativeWords.reduce A w b,by change NativeWords.reduce A w (2*b)=_;rw [map_mul,map_ofNat]⟩

noncomputable def jetMap {w ell:ℕ} (hw:0<w) (hl:0<ell) (two:φ 2=0):Jet (NativeWords.Word A w) ell→+*K:=
  (wordMap φ w hw two).comp (jetConstant hl)

omit [Fintype K] in
theorem jet_kernel {w ell:ℕ} (hw:0<w) (hl:0<ell) (two:φ 2=0) (kernel:∀a:A,φ a=0 → (2:A)∣a)
    (x:Jet (NativeWords.Word A w) ell) (h:jetMap φ hw hl two x=0):
    ∃b c:Jet (NativeWords.Word A w) ell,x=2*b+jetV (NativeWords.Word A w) ell*c:=by
  obtain ⟨t,ht⟩:=word_kernel φ w hw two kernel (jetConstant hl x) h
  obtain ⟨b,hb⟩:=jetConstant_surjective (R:=NativeWords.Word A w) hl t
  have reduced:jetConstant hl (x-2*b)=0:=by rw [map_sub,map_mul,map_ofNat,hb,ht,sub_self]
  obtain ⟨c,hc⟩:=jetConstant_kernel hl _ reduced
  exact ⟨b,c,by rw [←hc];ring⟩

theorem actual {w ell:ℕ} (hw:0<w) (hl:0<ell) (two:φ 2=0) (kernel:∀a:A,φ a=0 → (2:A)∣a)
    (n:ℕ) (card:Fintype.card K=2^(n+1)) (x:Jet (NativeWords.Word A w) ell) (regular:IsUnit x):
    x*inverse x n w ell=1:=by
  have order:((2:Jet (NativeWords.Word A w) ell)^w)=0:=by
    have eq:=congrArg (AdjoinRoot.of ((Polynomial.X:(NativeWords.Word A w)[X])^ell)) (NativeWords.two_zero A w)
    simpa only [map_pow,map_ofNat,map_zero] using eq
  exact unit (jetMap φ hw hl two) (jetV (NativeWords.Word A w) ell) n w ell card order (jetV_pow ..)
    (jet_kernel φ hw hl two kernel) x (regular.map (jetMap φ hw hl two)).ne_zero

#print axioms jet_kernel
#print axioms actual
end Paper7.PermissionCoordinateResidue
