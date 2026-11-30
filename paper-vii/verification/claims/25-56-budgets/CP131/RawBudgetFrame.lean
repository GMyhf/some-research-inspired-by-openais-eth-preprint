import CP131.RawBudget

namespace Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.Emit NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.GateQueries
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation NativeGraphQuery

/-- No uncapped interpretation of the old B-bit ABI can recover both answers. -/
theorem fixedWidthCollision :
    Code.width 4 1 = 3 ∧ Code.field 3 4 = Code.field 3 8 ∧
    ¬ ∃ f : List Bool → Nat, ∀ k, f (Code.field 3 k) = min k (4+1) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨f,h⟩
  have one := h 4
  have two := h 8
  have eq : Code.field 3 4 = Code.field 3 8 := by decide
  rw [eq] at one
  omega

/-- Raw framing can be rejected by the same physical printer. A trailing
nonempty word is used to test exact consumption, including trailing zero bits. -/
def listedFile (p : Graph w g) (out : Fin g) (r k s h : Nat) (extra : List Bool) :=
  Fields.unary w ++ (sourceFile p out r k s h ++ extra)

structure Frame (m : Int → Bool) (N w g B r k s h : Nat) (xs : List Bool) : Prop where
  lengthBound : w+1+xs.length+(r+1)+r+(s+1)+s ≤ N
  sizeEq : xs.length = g*(6+2*B)+4*B+1
  names : w+g ≤ N
  first : ResidueHeaders.Header m 0 w
  second : ResidueHeaders.Header m (w+1) B
  gates : view m (w+1+(B+1)+B) B = Code.field B g
  circuit : view m (w+1) xs.length = xs
  firstSize : ResidueHeaders.Header m (w+1+xs.length) r
  firstDigits : view m (w+1+xs.length+(r+1)) r = Code.field r k
  secondSize : ResidueHeaders.Header m (w+1+xs.length+(r+1)+r) s
  secondDigits : view m (w+1+xs.length+(r+1)+r+(s+1)) s = Code.field s h

/-- The readback is obtained by splitting a single real input view. -/
theorem frameFromTape (p : Graph w g) (out : Fin g) (r k s h : Nat) (extra : List Bool)
    (m : Int → Bool) (old : agree (listedFile p out r k s h extra).length m (memory (listedFile p out r k s h extra))) :
    Frame m (listedFile p out r k s h extra).length w g (Code.width w g) r k s h (source p out) := by
  let B := Code.width w g
  let xs := source p out
  let ys := listedFile p out r k s h extra
  let C := circuit p out
  let tail := Code.block B C.table ++ Code.field B (Code.address C.output)
  let ls := [Fields.unary w, Fields.unary B, Code.field B w, Code.field B g, tail,
    budgetField r k, budgetField s h, extra]
  let coarse := [Fields.unary w, xs, Fields.unary r, Code.field r k, Fields.unary s, Code.field s h, extra]
  have spell : ls.flatten = ys := by
    simp [ls, tail, ys, listedFile, sourceFile, source, circuit, C, B, Code.write, Fields.unary, List.append_assoc]
  have spelling : coarse.flatten = ys := by
    simp [coarse, ys, xs, listedFile, sourceFile, budgetField, List.append_assoc]
  have whole : view m 0 ys.length = ys :=
    (view_stable 0 _ ys.length _ _ old (by omega)).trans (memory_view _)
  have fine := ResidueSegments.separated m 0 ls (by rw [spell]; exact whole)
  have blocks := ResidueSegments.separated m 0 coarse (by rw [spelling]; exact whole)
  simp only [ls,List.map_cons,List.map_nil,ResidueSegments.parts,List.cons.injEq,and_true,
    ResidueSegments.unary_length,Code.field_length,Nat.zero_add] at fine
  simp only [coarse,List.map_cons,List.map_nil,ResidueSegments.parts,List.cons.injEq,and_true,
    ResidueSegments.unary_length,Code.field_length,Nat.zero_add] at blocks
  have total : ys.length = w+1+xs.length+(r+1)+r+(s+1)+s+extra.length := by
    simp [ys,listedFile,sourceFile,xs,ResidueSegments.unary_length,Nat.add_assoc]
  have sizeEq : xs.length = g*(6+2*B)+4*B+1 := Code.size C
  have gg : g ≤ g*(6+2*B) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨by change w+1+xs.length+(r+1)+r+(s+1)+s ≤ ys.length; omega, sizeEq, by change _ ≤ ys.length; omega,
    fine.1, fine.2.1, fine.2.2.2.1, blocks.2.1, blocks.2.2.1, blocks.2.2.2.1,
    blocks.2.2.2.2.1, blocks.2.2.2.2.2.1⟩

/-- Framing never loads k or h into a counter. N is the measured length of
all input bytes. The temporary power board starts beyond their end. -/
structure Board (m : Int → Bool) (N C U : Nat) : Prop where
  grid : Powers m (N+N+2) N C
  ample : N+1 ≤ U
  space : N+N+2 ≤ C

private theorem unBind (n a : Term d) (body : Plan (d+1)) (v : Fin d → Nat)
    (m : Int → Bool) (N C U z : Nat) (b : Board m N C U) (ne : n.eval v=N)
    (raw : ResidueHeaders.Header m (a.eval v) z) (off : a.eval v ≤ N) (small : z ≤ N) :
    text_ U m C (bindUnary n a body) v = text_ U m C body (extend v z) := by
  apply unary_bind n a body v m C U z raw (ne ▸ small) (ne ▸ b.ample)
  have := b.space
  omega

private theorem natBind (n a w : Term d) (body : Plan (d+1)) (v : Fin d → Nat)
    (m : Int → Bool) (N C U z : Nat) (b : Board m N C U) (ne : n.eval v=N)
    (ww : w.eval v ≤ N) (zz : z ≤ N) (room : a.eval v + w.eval v ≤ C)
    (fits : z < 2^w.eval v) (raw : view m (a.eval v) (w.eval v)=Code.field (w.eval v) z) :
    text_ U m C (bindField (powerBase n) n a w body) v = text_ U m C body (extend v z) := by
  apply field_bind (powerBase n) n a w body v m C U z
    (by rw [power_base,ne];exact b.grid) (ne ▸ ww) (ne ▸ zz) (ne ▸ b.ample) room fits raw

private theorem cpBind (n a w c : Term d) (body : Plan (d+1)) (v : Fin d → Nat)
    (m : Int → Bool) (N C U z : Nat) (b : Board m N C U) (ne : n.eval v=N)
    (ww : w.eval v ≤ N) (cc : c.eval v ≤ N) (room : a.eval v + w.eval v ≤ C)
    (fits : z < 2^w.eval v) (raw : view m (a.eval v) (w.eval v)=Code.field (w.eval v) z) :
    text_ U m C (bindClip (powerBase n) n a w c body) v = text_ U m C body (extend v (min z (c.eval v))) := by
  exact clipBind _ n a w c body v m C U z (by rw [power_base,ne];exact b.grid)
    (ne ▸ ww) (ne ▸ cc) (ne ▸ b.ample) room fits raw

/-- Conditional on consuming the true measured input exactly, copy the whole
circuit and print the two selected numbers in the baseline's B-bit format. -/
def emit (n endPos w len B k h : Term d) : Plan d :=
  .guard_ (.pure_ (.eq endPos n)) (.seq (interval (succT w) len)
    (.seq (word (powerBase n) n B k) (word (powerBase n) n B h)))

def readBudgets (n w g b r s posK posH : Term d) : Plan d :=
  bindClip (powerBase n) n posK r (w.plus g)
    (bindClip (powerBase n.up) n.up posH.up s.up w.up
      (emit n.up.up (posH.plus s).up.up w.up.up (Raw.size g b).up.up b.up.up index.up index))

def readS (n w g b r start : Term d) : Plan d :=
  let a := start.plus (succT r)
  let z := a.plus r
  bindUnary n z (readBudgets n.up w.up g.up b.up r.up index a.up (z.up.plus (succT index)))

def readR (n w g b : Term d) : Plan d :=
  let start := (succT w).plus (Raw.size g b)
  bindUnary n start (readS n.up w.up g.up b.up index start.up)

def readG (n w b : Term d) : Plan d :=
  bindField (powerBase n) n (gatesAt w b) b (readR n.up w.up index b.up)

def parsePlan (n : Term d) : Plan d :=
  bindUnary n (.constant 0) (bindUnary n.up (succT index) (readG n.up.up index.up index))

section
variable {d N C U w g B r k s h : Nat} {xs : List Bool} {m : Int → Bool}
variable (b : Board m N C U) (f : Frame m N w g B r k s h xs)
variable (gfits : w+g+2 < 2^B) (kfits : k < 2^r) (hfits : h < 2^s)

def expected (N w g B r k s h : Nat) (xs : List Bool) : List Bool :=
  if w+1+xs.length+(r+1)+r+(s+1)+s=N then xs ++ (Code.field B (min k (w+g)) ++ Code.field B (min h w)) else []

include b f gfits

private theorem emitted (n e W len bits K H : Term d) (v : Fin d → Nat)
    (ne : n.eval v=N) (ee : e.eval v=w+1+xs.length+(r+1)+r+(s+1)+s) (we : W.eval v=w)
    (le : len.eval v=xs.length) (be : bits.eval v=B)
    (ke : K.eval v=min k (w+g)) (he : H.eval v=min h w) :
    text_ U m C (emit n e W len bits K H) v=expected N w g B r k s h xs := by
  have field (x : Term d) (cap : x.eval v ≤ w+g) :
      text_ U m C (word (powerBase n) n bits x) v=Code.field B (x.eval v) := by
    have sz := f.sizeEq
    have en := b.ample
    have ln := f.lengthBound
    rw [←be]
    apply word_ (powerBase n) n bits x U v m C (by rw [power_base,ne];exact b.grid)
      (by omega) (by omega) (ne ▸ cap.trans f.names) (by rw [be]; omega)
  have lim := f.lengthBound
  have ample := b.ample
  have space := b.space
  have start : (succT W).eval v=w+1 := congrArg (·+1) we
  have copy := interval_ (succT W) len U v m C (by omega) (by rw [start];omega)
  rw [start,le,f.circuit] at copy
  simp only [emit,text_,Rel.holds,Test.holds,expected,ee,ne]
  split
  · rw [copy, field K (by omega), field H (by omega), ke, he]
  · rfl

include kfits hfits

private theorem budgetsRead (n W G bits R S a z : Term d) (v : Fin d → Nat)
    (ne : n.eval v=N) (we : W.eval v=w) (ge : G.eval v=g) (be : bits.eval v=B)
    (re : R.eval v=r) (se : S.eval v=s)
    (ae : a.eval v=w+1+xs.length+(r+1)) (ze : z.eval v=w+1+xs.length+(r+1)+r+(s+1)) :
    text_ U m C (readBudgets n W G bits R S a z) v=expected N w g B r k s h xs := by
  have ln := f.lengthBound
  have sp := b.space
  have cap : (W.plus G).eval v=w+g := congrArg₂ (·+·) we ge
  unfold readBudgets
  rw [cpBind _ _ _ _ _ v m N C U k b ne (by omega) (cap ▸ f.names) (by omega)
    (re ▸ kfits) (by rw [ae,re];exact f.firstDigits),cap]
  rw [cpBind _ _ _ _ _ _ m N C U h b (by simpa only [Term.lifted] using ne)
    (by rw [Term.lifted,se];omega) (by rw [Term.lifted,we];have := f.names;omega)
    (by rw [Term.lifted,Term.lifted,ze,se];omega) (by rw [Term.lifted,se];exact hfits)
    (by rw [Term.lifted,Term.lifted,ze,se];exact f.secondDigits)]
  rw [Term.lifted,we]
  apply emitted b f gfits
  · simpa only [Term.lifted] using ne
  · simp only [Term.lifted];change z.eval v+S.eval v=_;rw [ze,se]
  · simpa only [Term.lifted] using we
  · rw [Term.lifted,Term.lifted,size_value,ge,be,f.sizeEq]
  · simpa only [Term.lifted] using be
  · rw [Term.lifted,index_value]
  · rw [index_value]

private theorem secondRead (n W G bits R start : Term d) (v : Fin d → Nat)
    (ne : n.eval v=N) (we : W.eval v=w) (ge : G.eval v=g) (be : bits.eval v=B)
    (re : R.eval v=r) (startEq : start.eval v=w+1+xs.length) :
    text_ U m C (readS n W G bits R start) v=expected N w g B r k s h xs := by
  have ln := f.lengthBound
  let a := start.plus (succT R)
  let z := a.plus R
  have ae : a.eval v=w+1+xs.length+(r+1) := by change start.eval v+(R.eval v+1)=_; rw [startEq,re]
  have ze : z.eval v=w+1+xs.length+(r+1)+r := by change a.eval v+R.eval v=_;rw [ae,re]
  unfold readS
  rw [unBind _ z _ v m N C U s b ne (ze ▸ f.secondSize) (by omega) (by omega)]
  apply budgetsRead b f gfits kfits hfits
  · simpa only [Term.lifted] using ne
  · simpa only [Term.lifted] using we
  · simpa only [Term.lifted] using ge
  · simpa only [Term.lifted] using be
  · simpa only [Term.lifted] using re
  · rw [index_value]
  · simpa only [Term.lifted] using ae
  · change z.up.eval (extend v s)+(index.eval (extend v s)+1)=_;rw [Term.lifted,index_value,ze]

private theorem firstRead (n W G bits : Term d) (v : Fin d → Nat)
    (ne : n.eval v=N) (we : W.eval v=w) (ge : G.eval v=g) (be : bits.eval v=B) :
    text_ U m C (readR n W G bits) v=expected N w g B r k s h xs := by
  have ln := f.lengthBound
  let start := (succT W).plus (Raw.size G bits)
  have se : start.eval v=w+1+xs.length := by
    change W.eval v+1+(Raw.size G bits).eval v=_;rw [size_value,ge,be,we,f.sizeEq]
  unfold readR
  rw [unBind _ start _ v m N C U r b ne (se ▸ f.firstSize) (by omega) (by omega)]
  apply secondRead b f gfits kfits hfits
  · simpa only [Term.lifted] using ne
  · simpa only [Term.lifted] using we
  · simpa only [Term.lifted] using ge
  · simpa only [Term.lifted] using be
  · rw [index_value]
  · simpa only [Term.lifted] using se

private theorem gatesRead (n W bits : Term d) (v : Fin d → Nat)
    (ne : n.eval v=N) (we : W.eval v=w) (be : bits.eval v=B) :
    text_ U m C (readG n W bits) v=expected N w g B r k s h xs := by
  have pos : (gatesAt W bits).eval v=w+1+(B+1)+B := by
    change W.eval v+1+(bits.eval v+1)+bits.eval v=_;rw [we,be]
  have ln := f.lengthBound
  have sz := f.sizeEq
  have nm := f.names
  have sp := b.space
  unfold readG
  rw [natBind _ _ _ _ v m N C U g b ne (by omega) (by omega) (by rw [pos];omega)
    (by rw [be];omega) (by rw [pos,be];exact f.gates)]
  apply firstRead b f gfits kfits hfits
  · simpa only [Term.lifted] using ne
  · simpa only [Term.lifted] using we
  · rw [index_value]
  · simpa only [Term.lifted] using be

theorem planRead (n : Term d) (v : Fin d → Nat) (ne : n.eval v=N) :
    text_ U m C (parsePlan n) v=expected N w g B r k s h xs := by
  have ln := f.lengthBound
  have sz := f.sizeEq
  have nm := f.names
  unfold parsePlan
  rw [unBind _ (.constant 0) _ v m N C U w b ne f.first (by change 0≤N;omega) (by omega)]
  have off : (succT index).eval (extend v w)=w+1 := congrArg (·+1) (index_value ..)
  rw [unBind _ _ _ _ m N C U B b ((Term.lifted ..).trans ne) (off ▸ f.second) (by omega) (by omega)]
  apply gatesRead b f gfits kfits hfits
  · simpa only [Term.lifted] using ne
  · rw [Term.lifted,index_value]
  · rw [index_value]
end

end Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.frameFromTape
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.planRead
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.fixedWidthCollision
