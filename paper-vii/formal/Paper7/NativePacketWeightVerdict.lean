import Paper7.NativePacketWeightInputFrame

/-! The full caller's verdict reads only actual code fields and the
original exponent bank. Legal typed choices pass exactly at their
original dependent degree; all other field values are checked as well. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionCompanionPolynomial Polynomial
open scoped Polynomial

theorem verdict_value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (z:AlgebraWord f w ell) (H groupWidth choiceWidth:ℕ) (T:Word (a+1))
    (width:∀h r k,dense β p h r k<2^H) (choiceBound:2^(d+1)*K+1≤2^(choiceWidth+1))
    (m:ℤ→Bool) (codes:Fin (L.rows p g)→ℕ) (bounds:∀i,codes i<2^(choiceWidth+1))
    (data:Input f hm degree L s β p g order x z H groupWidth choiceWidth T m codes):
    let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
    let out:=rows 0 m (verdict.rows v)
    (∀j:ℕ,j < inputT.eval v → out j=m j) ∧
      (out (inputT.eval v)=true ↔ ∃!pick:Fin (L.rows p g)→Option (Target s p g d K),
        (∀i,NativeChosenRow.choiceCode (pick i)=codes i) ∧ ModeChoices.degreeOf pick=β p g):=by
  let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
  have fields:=read_source f L s β p g order x H groupWidth choiceWidth T.val m data.source
  have ran:=NativeChoiceVerdict.original β p g choiceWidth (choicesT.eval v) H (exponentsT.eval v) (inputT.eval v)
    m codes (rooms v).2.1 (exponent_room v g.isLt) choiceBound bounds (width g) data.choices fields.2.2
  dsimp only
  rw [verdict,NativeFamilyCompose.zero_rows,verdict_values]
  exact ran

theorem verdict_choice (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (z:AlgebraWord f w ell) (H groupWidth choiceWidth:ℕ) (T:Word (a+1))
    (width:∀h r k,dense β p h r k<2^H) (choiceBound:2^(d+1)*K+1≤2^(choiceWidth+1))
    (m:ℤ→Bool) (pick:Fin (L.rows p g)→Option (Target s p g d K))
    (data:Input f hm degree L s β p g order x z H groupWidth choiceWidth T m
      (fun i=>NativeChosenRow.choiceCode (pick i))):
    let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
    let out:=rows 0 m (verdict.rows v)
    (∀j:ℕ,j < inputT.eval v → out j=m j) ∧
      out (inputT.eval v)=decide (ModeChoices.degreeOf pick=β p g):=by
  classical
  have bounds:∀i,NativeChosenRow.choiceCode (pick i)<2^(choiceWidth+1):=by
    intro i
    have h:=NativeChoiceVerdict.choice_bound (pick i)
    omega
  have ran:=verdict_value f hm degree L s β p g order x z H groupWidth choiceWidth T
    width choiceBound m (fun i=>NativeChosenRow.choiceCode (pick i)) bounds data
  refine ⟨ran.1,?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,ran.2]
  constructor
  · rintro ⟨q,⟨codes,exponent⟩,_⟩
    have same:q=pick:=by
      funext i
      exact NativeChosenRow.code_injective (codes i)
    simpa only [same] using exponent
  · intro exponent
    refine ⟨pick,⟨fun _=>rfl,exponent⟩,?_⟩
    intro q hq
    funext i
    exact NativeChosenRow.code_injective (hq.1 i)

#print axioms verdict_value
#print axioms verdict_choice
end Paper7.NativePacketWeight
