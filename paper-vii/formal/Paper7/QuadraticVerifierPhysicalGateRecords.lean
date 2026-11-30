import Paper7.QuadraticVerifierPhysicalGatePatch

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open SharedCircuit TruthCNF CircuitEncoding NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter

def stepWidth (B : Term k):=(.constant 6:Term k).plus ((.constant 2:Term k).times B)
theorem stepWidth_value (B : Term k) (v : Fin k→ℕ):(stepWidth B).eval v=6+2*B.eval v:=by
  simp only [stepWidth,Term.plus,Term.eval,Bin.eval,Term.times_value]

theorem read_view (m : ℤ→Bool) (a W : ℕ) (xs : List Bool) (len : xs.length=W)
    (all_ : ∀j<W,m (a+j:ℕ)=byte xs j):NativeBinary.view m a W=xs:=by
  rw [view_ofFn];apply List.ext_getElem (by rw [List.length_ofFn,len]);intro i hi hj
  rw [List.getElem_ofFn];exact (all_ i (len ▸ hj)).trans (by simp [byte,List.getElem?_eq_getElem hj])

def paint (T G W B mat from_ row a b dst : Term k):Family k:=
  writeRect G (stepWidth B) dst (changed T.up.up.up G.up.up.up W.up.up.up B.up.up.up mat.up.up.up from_.up.up.up
    row.up.up.up a.up.up.up b.up.up.up (level k) (column k))

set_option maxHeartbeats 800000 in
theorem rewritten (T G W B mat from_ row a b dst : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (p : Program (Gate (Fin w)) g) (c : Fin g→Bool)
    (t : T.eval v=SelectedIndex.count c) (g_ : G.eval v=g)
    (fit : mat.eval v+T.eval v*G.eval v≤dst.eval v) (raw : Ranked m (mat.eval v) (T.eval v) (G.eval v) (name c))
    (fit_ : from_.eval v+g*(6+2*B.eval v)≤dst.eval v)
    (data_ : NativeBinary.view m (from_.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none))):
    let d:=fun s=>light (a.eval v) (b.eval v) (W.eval v+s)
    let out:=rows 0 m ((paint T G W B mat from_ row a b dst).rows v)
    NativeBinary.view out (dst.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (replacement c d (row.eval v))) ∧ agree (dst.eval v) out m:=by
  let d:=fun s=>light (a.eval v) (b.eval v) (W.eval v+s)
  let Q:=table p (replacement c d (row.eval v));let P:=table p (fun _=>none)
  let f:=fun i j : ℕ=>if h:i<g then byte (page (B.eval v) Q ⟨i,h⟩) j else false
  let width_:=6+2*B.eval v
  have W_:(stepWidth B).eval v=width_:=stepWidth_value .. 
  let recipe:=changed T.up.up.up G.up.up.up W.up.up.up B.up.up.up mat.up.up.up from_.up.up.up row.up.up.up a.up.up.up b.up.up.up (level k) (column k)
  have target:=array G (stepWidth B) dst recipe v m f (by
    intro mem prior i hi j hj;let v':=env v 0 i j
    have ii:i<g:=hi.trans_eq g_;let I:Fin g:=⟨i,ii⟩
    have jj:j<6+2*B.eval v:=hj.trans_eq (stepWidth_value B v)
    have read_:=((pages _ P m _).mp data_) I
    have cell:=byte_view m _ _ _ read_ j jj
    have bounds:=within (from_.eval v) g width_ i j ii jj
    have real:m (from_.eval v+i*width_+j:ℕ)=byte (page (B.eval v) P I) j:=cell
    have location:=prior _ (bounds.trans_le fit_)
    have ns:Ranked mem (mat.eval v) (T.eval v) (G.eval v) (name c):=fun s hs h hh=>
      (prior _ ((within _ _ _ _ _ hs hh).trans_le fit)).symm.trans (raw s hs h hh)
    have over:dst.eval v≤dst.eval v+i*(stepWidth B).eval v+j:=by omega
    obtain ⟨_,gx,jx⟩:=selections v 0 i j
    have result:=patched T.up.up.up G.up.up.up W.up.up.up B.up.up.up mat.up.up.up from_.up.up.up row.up.up.up a.up.up.up b.up.up.up
      (level k) (column k) v' mem (dst.eval v+i*(stepWidth B).eval v+j) c I (page (B.eval v) P I)
      (by simpa only [v',raised] using t) (by simpa only [v',raised] using g_) gx
      (by simpa only [v',raised] using fit.trans over) (by simpa only [v',raised] using ns)
      (by simpa only [v',raised,g_] using fit_.trans over) (by simpa only [v',jx,raised] using jj)
      (by simpa only [v',jx,raised] using location.symm.trans real)
    simp only [v',raised,jx] at result
    rw [show f i j=byte (page (B.eval v) Q I) j from dif_pos ii]
    change Formula.Yields _ _ mem _ (byte (page (B.eval v) (table p (replacement c d (row.eval v))) I) j)
    rw [page_override]
    change recipe.Yields (env v 0 i j) mem _ (byte (match replacement c d (row.eval v) I with | none=>page (B.eval v) P I | some x=>constantPage (B.eval v) x) j) at result
    cases h:replacement c d (row.eval v) I <;>simpa only [h] using result)
  refine ⟨(pages (B.eval v) Q _ _).mpr ?_,target.2⟩
  intro i;apply read_view _ _ _ _ (page_length ..);intro j hj
  simpa only [f,dif_pos i.isLt,W_] using target.1 i.val (g_ ▸ i.isLt) j (by rwa [stepWidth_value])

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.rewritten
