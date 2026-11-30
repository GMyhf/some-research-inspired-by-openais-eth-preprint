import Paper7.AlgebraPermissionGaussianOffsets

/-! Record the cumulative row-swap parity and survival bit. The
next denominator is the chosen pivot on surviving runs and the
ordinary stored one on every inactive path. -/
namespace Paper7.PermissionGaussianCommit
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter PermissionGaussianOffsets

def toggle (x y:Bool):Bool:=x.xor (!y)
def ops (w s found first d:ℕ):List Row:=
  [gate (live w s) found (live w d) (· && ·),gate (odd w s) first (odd w d) toggle]
def code_ (w s found first a one d:ℕ):List Row:=ops w s found first d++
  PermissionGaussianSwapCells.tailCode w a one (live w d) d (matrix w d)
def emit (w s found first a one d:Term u):Family u:=.seq
  (.seq (gateTemplate (liveT w s) found (liveT w d) (· && ·))
    (gateTemplate (oddT w s) first (oddT w d) toggle))
  (PermissionGaussianSwapCells.tailT w a one (liveT w d) d (matrixT w d))

theorem printed (w s found first a one d:Term u) (v:Fin u→ℕ):(emit w s found first a one d).rows v=
    code_ (w.eval v) (s.eval v) (found.eval v) (first.eval v) (a.eval v) (one.eval v) (d.eval v):=by
  simp only [emit,Family.rows,gateTemplate,PermissionGaussianSwapCells.tail_printed,liveT,oddT,matrixT,
    Term.plus,Term.eval,Bin.eval,code_,ops,live,odd,matrix,gate,List.singleton_append]

theorem flags (w s found first d:ℕ) (m:ℤ→Bool) (hs:odd w s<d) (hf:first<d):
    let t:=rows 0 m (ops w s found first d)
    (∀i:ℕ,i<d → t i=m i) ∧ t (live w d)=(m (live w s) && m found) ∧ t (odd w d)=toggle (m (odd w s)) (m first):=by
  let a:=writeRow 0 m (gate (live w s) found (live w d) (· && ·))
  change (∀i:ℕ,i<d → (writeRow 0 a (gate (odd w s) first (odd w d) toggle)) i=m i) ∧ _
  have dl:d≤live w d:=Nat.le_add_right ..
  have dl':live w d<odd w d:=Nat.lt_succ_self _
  have old (j:ℕ) (lo:j<d):a j=m j:=by simp (disch:=omega) [a,gate_value,if_neg]
  refine ⟨fun i hi=>by simp (disch:=omega) [gate_value,if_neg,old i hi],?_,?_⟩
  · change writeRow 0 a (gate (odd w s) first (odd w d) toggle) (live w d)=_
    simp (disch:=omega) [gate_value,if_neg,a]
  · change writeRow 0 a (gate (odd w s) first (odd w d) toggle) (odd w d)=_
    simp [gate_value,old _ hs,old _ hf]

theorem result (w s found first a one d:ℕ) (m:ℤ→Bool) (hs:odd w s<d) (hf:first<d)
    (ha:a+w≤d) (ho:one+w≤d):
    let t:=rows 0 m (code_ w s found first a one d)
    let good:=m (live w s) && m found
    (∀i:ℕ,i<d → t i=m i) ∧ t (live w d)=good ∧ t (odd w d)=toggle (m (odd w s)) (m first) ∧
      view t d w=(if good then view m a w else view m one w):=by
  let f:=rows 0 m (ops w s found first d)
  let temp:=matrix w d
  let g:=rows 0 f (muxRows w a one (live w d) temp)
  obtain ⟨old,ok,par⟩:=flags w s found first d m hs hf
  have dl:d+w≤temp:=by unfold temp matrix;omega
  have dodd:odd w d<temp:=by unfold temp matrix odd;omega
  have dact:live w d<temp:=by unfold temp matrix live;omega
  have saved (j:ℕ) (hj:j<temp):g j=f j:=mux_old _ _ _ _ _ _ j hj
  have copy_ (j:ℕ) (hj:j<d ∨ d+w≤j):rows 0 g (copyRows w (temp+2*w) d) j=g j:=copy_other _ _ _ _ _ hj
  simp only [code_,PermissionGaussianSwapCells.tailCode,rows_append]
  refine ⟨fun i hi=>(copy_ i (.inl hi)).trans ((saved i (by omega)).trans (old i hi)),
    (copy_ _ (.inr le_rfl)).trans ((saved _ dact).trans ok),
    (copy_ _ (.inr (by unfold odd;omega))).trans ((saved _ dodd).trans par),?_⟩
  change view (rows 0 g _) d w=_
  rw [copy_value w _ d g (.inr (by omega)),show view g (temp+2*w) w=_ from
    mux_value w a one (live w d) temp f (by omega) (by omega) dact,show f (live w d)=_ from ok,
    below_view m f d a w old ha,below_view m f d one w old ho]

#print axioms printed
#print axioms result
end Paper7.PermissionGaussianCommit
