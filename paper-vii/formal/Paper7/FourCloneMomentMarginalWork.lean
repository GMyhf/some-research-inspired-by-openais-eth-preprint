import Paper7.FourCloneMomentRoutedMarginal
import Paper7.FourCloneMomentAcquisition

/-! Read the two marginal numerators of the marked subdivision by
physical row/column scans and bounded-degree original table reads. Each
comparison, accumulation, and selected marginal evaluator is charged. -/
noncomputable section
namespace Paper7.FourCloneMoment.MarkedRows
open FinitePrecision NativeNetwork NativePackets NativeTiles SelectedRows ModeLabels MenuRows Locations
  PermissionUniversalVertex ZeroMode DenseIndexed Arithmetic
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F 0 r)
  (g:Fin r) (miss:∀v,¬Routing.last_ F (CNF.pinWire G v)) (p:ℕ)
def test (b:Prop) [Decidable b] (z:Unit→Paid (Word p)):Paid (Word p):=
  if b then ⟨(z ()).val,(z ()).ops+1⟩ else ⟨0,1⟩
def colCode (q:Fin B) (i:Fin (O.tiles.rows q g)) (j:Cols O.tiles q g):Paid (Word p):=
  test p (Hit O.tiles (Kernel.last a) q g i j) (fun _=>
    let v:=CNF.atPort G reg σ F O q g j.1 j.2
    CNF.markCode G reg σ F O g p v.1 v.2)
def rowCode (q:Fin B) (i:Fin (O.tiles.rows q g)):Paid (Word p):=
  fold false Finset.univ (colCode G reg σ F O g p q i)
def packetCode (e:CNF.Wire G) (q:Fin B):Paid (Word p):=fold false Finset.univ (fun i=>
  test p (wire G reg σ F O g q i=e) (fun _=>rowCode G reg σ F O g p q i))
def mappedCode (e:CNF.Wire G):Paid (Word p):=fold false Finset.univ (packetCode G reg σ F O g p e)
include miss in
theorem col_result (q:Fin B) (i:Fin (O.tiles.rows q g)) (j:Cols O.tiles q g):
    (colCode G reg σ F O g p q i j).val=if Hit O.tiles (Kernel.last a) q g i j then (priceColumn G reg σ F O g q j:Word p) else 0:=by
  unfold colCode test
  split_ifs with hit
  · let t:TileKey B r:=(q,g,j.1)
    let v:=CNF.atPort G reg σ F O q g j.1 j.2
    change (CNF.markCode G reg σ F O g p v.1 v.2).val=_
    rw [CNF.mark_val];change (CNF.localMark G reg σ F O t j.2:Word p)=(CNF.graphMark G reg σ F O t j.2:Word p)
    apply congrArg Nat.cast;apply CNF.background_mark _ _ _ _ _ _ _ _ miss
    intro yes;obtain ⟨z,pin⟩:=(Finset.mem_filter.mp yes).2
    let e:=F.colWire ⟨q,O.tiles.colAt q ⟨g,j.1,j.2⟩⟩
    have eq_:e=CNF.pinWire G z:=pin
    apply miss z;rw [←eq_];unfold Routing.last_ e;rw [Equiv.symm_apply_apply]
    exact (Routing.ends F q _ _ hit).2
  · rfl
include miss in
theorem row_result_ (q:Fin B) (i:Fin (O.tiles.rows q g)):
    (rowCode G reg σ F O g p q i).val=(rowMarginal G reg σ F O g q i:Word p):=by
  rw [rowCode,val_sum,rowMarginal,Nat.cast_sum];apply Finset.sum_congr rfl;intro j _
  rw [col_result G reg σ F O g miss];split_ifs <;>simp
include miss in
theorem actual (e:CNF.Wire G) (owned:O.rg e.1=g):
    (mappedCode G reg σ F O g p e).val=(digitMoment G reg σ F O g e:Word p):=by
  rw [on_wire G reg σ F O g miss e owned,physicalMarginal,mappedCode,val_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro q _;rw [packetCode,val_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro i _;unfold test;split_ifs
  · exact row_result_ G reg σ F O g miss p q i
  · simp
theorem cols_price (q:Fin B):Fintype.card (Cols O.tiles q g)≤2^a:=by
  let at_:=fun j:Cols O.tiles q g=>F.P.colSlot q (O.tiles.colAt q ⟨g,j.1,j.2⟩)
  apply (Fintype.card_le_of_injective at_ ?_).trans_eq (Fintype.card_fin _)
  intro i j eq_;exact eq_of_heq (Sigma.mk.inj ((O.tiles.colAt q).injective (F.P.col_inj q eq_))).2
theorem rows_price (q:Fin B):O.tiles.rows q g≤2^a:=by
  let at_:=fun i:Fin (O.tiles.rows q g)=>F.P.rowSlot q (O.tiles.rowAt q ⟨g,i⟩)
  have inj:Function.Injective at_:=fun i j eq_=>eq_of_heq (Sigma.mk.inj ((O.tiles.rowAt q).injective (F.P.row_inj q eq_))).2
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective at_ inj
def colOps (m:ℕ):=122884+m*114690
def rowOps (m L:ℕ):=1+L*(colOps m+1)
def packOps (m L:ℕ):=1+L*(rowOps m L+2)
def marginalOps (m L B:ℕ):=1+B*(packOps m L+1)
theorem price (e:CNF.Wire G):(mappedCode G reg σ F O g p e).ops≤marginalOps (Fintype.card (CNF.Wire G)) (2^a) B:=by
  let m:=Fintype.card (CNF.Wire G);let L:=2^a
  have cols (q:Fin B) (i:Fin (O.tiles.rows q g)) (j:Cols O.tiles q g):(colCode G reg σ F O g p q i j).ops≤colOps m:=by
    unfold colCode test;split
    · let v:=CNF.atPort G reg σ F O q g j.1 j.2
      have h:=CNF.mark_ops G reg σ F O g p v.1 v.2
      change (CNF.markCode G reg σ F O g p v.1 v.2).ops+1≤122884+m*114690;dsimp only [m];omega
    · change 1≤122884+_;omega
  have rows (q:Fin B) (i:Fin (O.tiles.rows q g)):(rowCode G reg σ F O g p q i).ops≤rowOps m L:=by
    apply (cost false Finset.univ _ _ (cols q i)).trans
    rw [Finset.card_univ];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (cols_price G reg σ F O g q)) _
  have packets (q:Fin B):(packetCode G reg σ F O g p e q).ops≤packOps m L:=by
    apply (cost false Finset.univ _ (rowOps m L+1) ?_).trans
    · rw [Finset.card_univ,Fintype.card_fin];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (rows_price G reg σ F O g q)) _
    · intro i;unfold test;split
      · exact Nat.succ_le_succ (rows q i)
      · simp
  exact (cost false Finset.univ _ _ packets).trans_eq (by simp only [Finset.card_univ,Fintype.card_fin,marginalOps,m,L])
end Paper7.FourCloneMoment.MarkedRows
#print axioms Paper7.FourCloneMoment.MarkedRows.actual
#print axioms Paper7.FourCloneMoment.MarkedRows.price
