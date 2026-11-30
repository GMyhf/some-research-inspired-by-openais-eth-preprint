import Paper7.AlgebraPermissionJetProductFile

/-! Full coordinatewise addition and subtraction on retained physical
word banks. Each subtractor uses a high complemented word before
copying the resulting difference to its exact output position. -/
namespace Paper7.PermissionJetLinearCells
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetProductCell

def reg (w a i:ℕ):=a+w*i
def packed (w n a:ℕ) (m:ℤ→Bool) (x:ℕ→Word w):Prop:=∀i,i<n → view m (reg w a i) w=encode w (x i)
def readOp (add:Bool) {w:ℕ} (x y:Word w):Word w:=if add then x+y else x-y
def cell (add:Bool) (w a b p s:ℕ):List Row:=
  if add then addRows w a b p (s+2*w+4) false
  else subRows w a b s (s+2*w+4)++copyRows w (s+w) p
def full (add:Bool) (w n a b d:ℕ):List Row:=
  (List.range n).flatMap (fun i=>cell add w (reg w a i) (reg w b i) (reg w d i) (reg w d n))

theorem effect (add:Bool) (w a b p s:ℕ) (m:ℤ→Bool) (x y:Word w)
    (ha:a+w≤p) (hb:b+w≤p) (end_:p+w≤s) (ax:view m a w=encode w x) (by_:view m b w=encode w y):
    let out:=rows 0 m (cell add w a b p s)
    (∀j:ℕ,j<p → out j=m j) ∧ view out p w=encode w (readOp add x y):=by
  cases add
  · let high:=rows 0 m (subRows w a b s (s+2*w+4))
    have before:=sub_old w a b s (s+2*w+4) m (by omega) (by omega)
    have diff:=word_sub w a b s (s+2*w+4) m x y (by omega) (by omega) (by omega) ax by_
    simp only [cell,Bool.false_eq_true,if_false,rows_append,readOp]
    exact ⟨fun j hj=>(copy_other w (s+w) p j high (.inl hj)).trans (before j (by omega)),
      (copy_value w (s+w) p high (.inr (by omega))).trans diff⟩
  · exact ⟨add_old w a b p _ m false ha hb (by omega),word_add w a b p _ m x y ha hb (by omega) ax by_⟩

theorem scan (add:Bool) (w n a b d:ℕ) (m:ℤ→Bool) (x y:ℕ→Word w)
    (aFit:reg w a n≤d) (bFit:reg w b n≤d) (ax:packed w n a m x) (by_:packed w n b m y):
    let out:=rows 0 m (full add w n a b d)
    (∀j:ℕ,j<d → out j=m j) ∧ packed w n d out (fun i=>readOp add (x i) (y i)):=by
  apply PermissionWordOutputs.scan
  intro i hi low old
  have aEnd:reg w a i+w≤d:=(after w a i n hi).trans aFit
  have bEnd:reg w b i+w≤d:=(after w b i n hi).trans bFit
  have dStart:d≤reg w d i:=Nat.le_add_right _ _
  exact effect add w _ _ _ _ low (x i) (y i) (aEnd.trans dStart) (bEnd.trans dStart) (after w d i n hi)
    ((below_view m low d _ w old aEnd).trans (ax i hi)) ((below_view m low d _ w old bEnd).trans (by_ i hi))

theorem pack {w ell e a:ℕ} (he:0<e) (m:ℤ→Bool) (x:ℕ→ℕ→Word w) (h:holds m ell e a x):
    packed w (ell*e) a m (fun i=>x (i/e) (i%e)):=by
  intro i hi
  have eq:slot w a e (i/e) (i%e)=reg w a i:=by unfold slot reg;rw [Nat.mul_comm (i/e) e,Nat.div_add_mod]
  rw [←eq];exact h _ _ ((Nat.div_lt_iff_lt_mul he).mpr hi) (Nat.mod_lt _ he)

theorem derived (add:Bool) (w ell e a b d:ℕ) (he:0<e) (m:ℤ→Bool) (x y:ℕ→ℕ→Word w)
    (aFit:reg w a (ell*e)≤d) (bFit:reg w b (ell*e)≤d) (ax:holds m ell e a x) (by_:holds m ell e b y):
    let out:=rows 0 m (full add w (ell*e) a b d)
    (∀j:ℕ,j<d → out j=m j) ∧ holds out ell e d (fun r i=>readOp add (x r i) (y r i)):=by
  obtain ⟨saved,val⟩:=scan add w _ a b d m _ _ aFit bFit (pack he m x ax) (pack he m y by_)
  refine ⟨saved,?_⟩;intro r i hr hi
  obtain ⟨div,mod⟩:=PermissionCoordinateInput.digits r i e hi
  have out:=val (r*e+i) (PermissionCoordinateGrid.address_lt _ _ _ _ hr hi)
  dsimp only at out;rw [div,mod] at out;exact out

#print axioms effect
#print axioms derived
end Paper7.PermissionJetLinearCells
