import Paper7.NativePacketWeightProgram
import Paper7.NativeCauchyEquivalence
import Paper7.NativeOriginalSourceProductFile

/-! The computed jet is identified with the original immutable word
algebra. This transports the exact signed packet weight, not merely its
parity or an abstract replacement coordinate. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeWordJet
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial BigOperators

theorem rowWeight_map {R S:Type} [CommRing R] [CommRing S] (φ:R≃+*S)
    {a B d groups K:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (small:d<a) (T:Word (a+1)) (z:R) (p:Fin B) (g:Fin groups) (x:PBits L p g)
    (pick:Fin (L.rows p g)→Option (Target s p g d K)):
    φ (rowWeight L s small T z p g x pick)=rowWeight L s small T (φ z) p g x pick:=by
  rw [rowWeight,map_prod,rowWeight]
  apply Finset.prod_congr rfl
  intro i _
  cases pick i with
  | none=>simp only [ModeChoices.action,apply_ite φ,map_sub,map_one,NativeCauchyEquivalence.local_map]
  | some u=>simp only [ModeChoices.action,apply_ite φ,map_neg,NativeCauchyEquivalence.target_map]

theorem weight_map {A R:Type} [CommRing A] [CommRing R] {w:ℕ} (φ:NativeWords.Word A w≃+*R)
    {a B d groups K:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (small:d<a) (T:Word (a+1)) (z:NativeWords.Word A w) (β:Address s d K)
    (p:Fin B) (g:Fin groups) (x:PBits L p g) (pick:Fin (L.rows p g)→Option (Target s p g d K)):
    φ (PacketCount.weight L s small T z β p g x pick)=
      if ModeChoices.degreeOf pick=β p g then
        rowWeight L s small T (φ z) p g x pick*SelectedPacket.sourcePowers L s β p g x else 0:=by
  classical
  change φ (if ModeChoices.degreeOf pick=β p g then
    rowWeight L s small T z p g x pick*SelectedPacket.sourcePowers L s β p g x else 0)=_
  simp only [apply_ite φ,map_mul,rowWeight_map,NativeOriginalSourceProduct.map_source,map_zero]

theorem original_output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (pick:Fin (L.rows p g)→Option (Target s p g d K))
    (z:NativeWords.Word (NativeOrder.Coeff f ell) w)
    (H groupWidth choiceWidth:ℕ) (width:∀h r k,dense β p h r k<2^H)
    (groupFit:groups≤2^(groupWidth+1)) (choiceBound:2^(d+1)*K+1≤2^(choiceWidth+1)):
    let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
    let xs:=originalFile f hm degree L s β p g order x (equiv (AdjoinRoot f) w ell z)
      H groupWidth choiceWidth (fun i=>NativeChosenRow.choiceCode (pick i))
    rep f hm degree (rows 0 (NativeBinary.memory xs) (program.rows v)) (accumulatorT.eval v)
      (equiv (AdjoinRoot f) w ell (PacketCount.weight L s small T z β p g x pick)):=by
  have data:=(input_file f hm degree L s β p g order x (equiv (AdjoinRoot f) w ell z)
    H groupWidth choiceWidth T (fun i=>NativeChosenRow.choiceCode (pick i))).2
  have computed:=(program_value f hm degree L s printed small T active β p g order x pick
    (equiv (AdjoinRoot f) w ell z) H groupWidth choiceWidth width groupFit choiceBound _ data).2
  rw [←weight_map (equiv (AdjoinRoot f) w ell) L s small T z β p g x pick] at computed
  exact computed

#print axioms rowWeight_map
#print axioms weight_map
#print axioms original_output
end Paper7.NativePacketWeight
