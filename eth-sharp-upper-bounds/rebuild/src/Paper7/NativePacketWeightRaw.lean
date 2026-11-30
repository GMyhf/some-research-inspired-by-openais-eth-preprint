import Paper7.NativePacketWeightReject
import Paper7.NativePacketWeightTransport
import Paper7.FinitePrecisionCreatedOracle

/-! The complete program now covers every original fixed-length guess
string. The old source encoder/decoder is used verbatim; invalid strings
return zero and valid strings return their original exact packet weight. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeWordJet
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial
attribute [local instance] Classical.propDecidable

def choiceWidth (d K:ℕ):ℕ:=d+1+K.size

theorem choice_width (d K:ℕ):2^(d+1)*K+1≤2^(choiceWidth d K+1):=by
  have nle:K<2^K.size:=Nat.size_le.mp le_rfl
  have bound:=Nat.mul_le_mul_left (2^(d+1)) (show K+1≤2^K.size by omega)
  rw [Nat.mul_add,Nat.mul_one] at bound
  have positive:0<2^(d+1):=Nat.two_pow_pos _
  have shape:2^(choiceWidth d K+1)=(2^(d+1)*2^K.size)*2:=by
    unfold choiceWidth
    rw [pow_add,pow_add,pow_one]
  rw [shape]
  omega

theorem code_label {B groups d K:ℕ} {s:Symbols B groups} {p:Fin B} {g:Fin groups}
    (pick:Option (Target s p g d K)):NativeChosenRow.choiceCode pick=PacketCount.label s pick:=by
  cases pick <;> rfl

theorem valid_codes {a B d groups K:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (p:Fin B) (g:Fin groups) (u:PacketCount.Raw L p g K) (valid:PacketCount.Valid L s u):
    ∀i,NativeChosenRow.choiceCode (PacketCount.readChoices L s u i)=FiniteThreshold.number (u i):=by
  intro i
  have same:=congrArg (fun v:PacketCount.Raw L p g K=>FiniteThreshold.number (v i)) (PacketCount.write_read L s u valid)
  change FiniteThreshold.number (FiniteThreshold.digits (PacketCount.bits d K)
    (PacketCount.label s (PacketCount.readChoices L s u i)))=FiniteThreshold.number (u i) at same
  rw [FiniteThreshold.number_digits _ _ (PacketCount.label_lt s _)] at same
  exact (code_label _).trans same

theorem valid_of_codes {a B d groups K:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (p:Fin B) (g:Fin groups) (u:PacketCount.Raw L p g K)
    (pick:Fin (L.rows p g)→Option (Target s p g d K))
    (codes:∀i,NativeChosenRow.choiceCode (pick i)=FiniteThreshold.number (u i)):PacketCount.Valid L s u:=by
  intro i
  rw [←codes i,code_label,PacketCount.parse_label]
  rfl

theorem raw_output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (u:PacketCount.Raw L p g K) (z:NativeWords.Word (NativeOrder.Coeff f ell) w)
    (H groupWidth:ℕ) (width:∀h r k,dense β p h r k<2^H) (groupFit:groups≤2^(groupWidth+1)):
    let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) (choiceWidth d K) T.val
    let xs:=originalFile f hm degree L s β p g order x (equiv (AdjoinRoot f) w ell z)
      H groupWidth (choiceWidth d K) (fun i=>FiniteThreshold.number (u i))
    rep f hm degree (rows 0 (NativeBinary.memory xs) (program.rows v)) (accumulatorT.eval v)
      (if PacketCount.Valid L s u then equiv (AdjoinRoot f) w ell
        (PacketCount.weight L s small T z β p g x (PacketCount.readChoices L s u)) else 0):=by
  classical
  let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) (choiceWidth d K) T.val
  let z':=equiv (AdjoinRoot f) w ell z
  let codes:=fun i=>FiniteThreshold.number (u i)
  let xs:=originalFile f hm degree L s β p g order x z' H groupWidth (choiceWidth d K) codes
  let m:=NativeBinary.memory xs
  have data:Input f hm degree L s β p g order x z' H groupWidth (choiceWidth d K) T m codes:=
    (input_file f hm degree L s β p g order x z' H groupWidth (choiceWidth d K) T codes).2
  by_cases valid:PacketCount.Valid L s u
  · simp only [if_pos valid]
    let pick:=PacketCount.readChoices L s u
    have data':Input f hm degree L s β p g order x z' H groupWidth (choiceWidth d K) T m
        (fun i=>NativeChosenRow.choiceCode (pick i)):=by
      refine ⟨data.source,data.rowFields,data.flags,?_,data.payload⟩
      intro i
      rw [valid_codes L s p g u valid i]
      exact data.choices i
    have computed:=(program_value f hm degree L s printed small T active β p g order x pick z'
      H groupWidth (choiceWidth d K) width groupFit (choice_width d K) m data').2
    rw [←weight_map (equiv (AdjoinRoot f) w ell) L s small T z β p g x pick] at computed
    exact computed
  · simp only [if_neg valid]
    apply rejected f hm degree L s β p g order x z' H groupWidth (choiceWidth d K) T
      width (choice_width d K) m codes (fun i=>FiniteThreshold.number_lt (u i)) data
    rintro ⟨pick,codes,_⟩
    exact valid (valid_of_codes L s p g u pick codes)

#print axioms choice_width
#print axioms valid_codes
#print axioms valid_of_codes
#print axioms raw_output
end Paper7.NativePacketWeight
