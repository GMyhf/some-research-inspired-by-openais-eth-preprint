import Paper7.NativePacketWeightTransport

/-! One fixed ordinary transducer computes every original packet-weight
coordinate from the complete finite source and actual choice fields.
The full byte cost is charged, and its output tape is rewound to zero. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeWordJet
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial
  CircuitLanguages NativeFinite MainReconstruction Polynomial
open scoped Polynomial

theorem binary_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n a B d groups K N:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (G:Layout a B) (L:TileMap G d groups) (s:Symbols B groups) (_printed:Printed L s) (_small:d<a)
        (T:Word (a+1)) (_active:Active d T) (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
        (x:PBits L p g) (pick:Fin (L.rows p g)→Option (Target s p g d K))
        (z:NativeWords.Word (NativeOrder.Coeff f ell) w) (H groupWidth choiceWidth:ℕ),
        (∀h r k,dense β p h r k<2^H) → groups≤2^(groupWidth+1) → 2^(d+1)*K+1≤2^(choiceWidth+1) →
        let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
        let xs:=originalFile f hm degree L s β p g order x (equiv (AdjoinRoot f) w ell z)
          H groupWidth choiceWidth (fun i=>NativeChosenRow.choiceCode (pick i))
        let source:=RawFamily.binarySource (by decide : 17≤252) v xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (i:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (accumulatorT.eval v) (n+1) q i) w=
            encode w (NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w
              ((finCongr degree).symm i,q) (PacketCount.weight L s _small T z β p g x pick)):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files program (by decide)
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n a B d groups K N f hm degree G L s printed small T active β p g order x pick z H groupWidth choiceWidth
    width groupFit choiceBound
  dsimp only
  intro q i
  let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
  let xs:=originalFile f hm degree L s β p g order x (equiv (AdjoinRoot f) w ell z)
    H groupWidth choiceWidth (fun i=>NativeChosenRow.choiceCode (pick i))
  have file_:=values v xs (slot w (accumulatorT.eval v) (n+1) q i) w
  have original:=original_output f hm degree L s printed small T active β p g order x pick z
    H groupWidth choiceWidth width groupFit choiceBound
  have coordinates:=(original q i q.isLt i.isLt).trans
    (congrArg (encode w) (component f hm degree _ q i))
  rw [original_coordinate] at coordinates
  exact file_.trans coordinates

#print axioms binary_file
end Paper7.NativePacketWeight
