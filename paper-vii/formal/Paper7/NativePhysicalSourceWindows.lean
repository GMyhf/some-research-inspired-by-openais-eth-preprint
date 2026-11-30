import Paper7.NativePhysicalPacketFormat

/-! Read the original file once into four verified physical windows.
The original coefficient array is the suffix of its single operand
and modulus payload and remains available after the dyadic pass. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary ModeLabels SelectedRows NativeMoment NativePacketPublicSource NativeWordJet FinitePrecision
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Flat Interpreter Public BooleanTree
open PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

theorem payload_layout (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (z:NativeWords.Word (NativeOrder.Coeff f ell) w) (m:ℤ→Bool)
    (read_:view m 0 (payloadFile f hm degree z).length=payloadFile f hm degree z):
    (payloadFile f hm degree z).length=(ell+1)*(n+1)*w ∧
    view m (ell*(n+1)*w) ((n+1)*w)=coefficientFile (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f):=by
  let c:=TruncatedProbeMenu.reduce w∘coeffs (n:=n) f
  let x:=array f hm degree (equiv (AdjoinRoot f) w ell z)
  let arg:=xBlock w ell (n+1) x;let mod_:=coefficientFile c
  have l:arg.length=ell*(n+1)*w:=bytes ..
  have r:mod_.length=(n+1)*w:=bytes ..
  have full:payloadFile f hm degree z=arg++mod_:=rfl
  have seen:view m 0 (arg++mod_).length=arg++mod_:=by rwa [←full]
  obtain ⟨_,last_⟩:=view_split m 0 arg mod_ seen
  rw [full,List.length_append,l,r];constructor
  · ring
  · simpa only [Nat.zero_add,l,r] using last_

theorem input_length (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B E K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (e:Locations a B E) (Y X:Fin E→Bool)
    (z:Pairs a B) (d:Fin a) (β:Address (symbols z d) d.val K):
    (completeInput f hm degree arg e Y X z d β).length=
      (ell+1)*(n+1)*w+E*edgeWidth a B+B*(2*a)*6+w.size*K*2^(d.val+1)*B:=by
  have lp:=(payload_layout f hm degree arg _ (memory_view _)).1
  simp only [completeInput,List.length_append,lp,graph_length,words_length,addressFile,NativeSourceProduct.exponent_length];omega

theorem actual_windows (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B E K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (e:Locations a B E) (Y X:Fin E→Bool)
    (z:Pairs a B) (d:Fin a) (β:Address (symbols z d) d.val K) (m:ℤ→Bool) (U:ℕ)
    (fits:(completeInput f hm degree arg e Y X z d β).length≤U)
    (unchanged:agree U m (memory (completeInput f hm degree arg e Y X z d β))):
    let P:=payloadFile f hm degree arg;let Xs:=geometry e Y X;let Z:=words z;let A:=addressFile z d β w.size
    let s:=(ell+1)*(n+1)*w;let b:=s+E*edgeWidth a B;let y:=b+B*(2*a)*6
    view m 0 s=P ∧ view m (ell*(n+1)*w) ((n+1)*w)=coefficientFile (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) ∧
    view m s Xs.length=Xs ∧ view m b Z.length=Z ∧ view m y A.length=A:=by
  let P:=payloadFile f hm degree arg;let G:=geometry e Y X;let Z:=words z;let A:=addressFile z d β w.size
  let xs:=completeInput f hm degree arg e Y X z d β
  have real:view m 0 xs.length=xs:=by
    apply Eq.trans _ (memory_view xs);apply view_congr;intro j hj;rw [Nat.zero_add];exact unchanged j (hj.trans_le fits)
  obtain ⟨pay,gza⟩:=view_split m 0 P (G++(Z++A)) real
  have lp:=(payload_layout f hm degree arg m pay).1
  have coef:=(payload_layout f hm degree arg m pay).2
  have pg:P.length=(ell+1)*(n+1)*w:=lp
  obtain ⟨g,za⟩:=view_split m (0+P.length) G (Z++A) gza
  obtain ⟨labels,ex⟩:=view_split m (0+P.length+G.length) Z A za
  simp only [Nat.zero_add,pg,show G.length=E*edgeWidth a B from graph_length ..,show Z.length=B*(2*a)*6 from words_length ..] at g labels ex
  dsimp only;refine ⟨pg ▸ pay,coef,?_,?_,ex⟩
  · simpa only [G,graph_length] using g
  · simpa only [Z,words_length] using labels
end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.actual_windows
