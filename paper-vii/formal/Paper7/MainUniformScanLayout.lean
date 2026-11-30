import Paper7.MainUniformMeasurementFiles
import Paper7.MainLayoutAssembly

/-! Explicit original-order group coordinates, bad character ordinals, and
little-endian word order give the physical scanner's specific valid layout. -/
noncomputable section
namespace Paper7.MainUniform.ScanLayout
open MainLayout Scope FilterRank MeasurementFiles Characters MainGroups MainMeasurements MainScan
open scoped BigOperators Polynomial

abbrev Source:=Scope.Bounded
abbrev Occ (c:Source) (f:Fin c.F):={i:Fin c.I // c.fac i=f}
variable (c:Source)

def members (t:Fin c.Q) (g:Fin c.r):=active (block c.toSource t g)
def varFiber (t:Fin c.Q) (g:Fin c.r):members c t g≃{v:Fin c.V // c.vgroup v t=g}:=
  Equiv.subtypeEquivRight (fun _=>by simp [members,active,block])
def coordinates (t:Fin c.Q):(Σg:Fin c.r,Fin (members c t g).card)≃Fin c.V:=
  (Equiv.sigmaCongrRight (fun g=>((ordinal (block c.toSource t g)).symm.trans (varFiber c t g)))).trans
    (Equiv.sigmaFiberEquiv (fun v=>c.vgroup v t))

theorem coord (t:Fin c.Q) (g:Fin c.r) (i:Fin (members c t g).card):
    coordinates c t ⟨g,i⟩=select (block c.toSource t g) i:=rfl
theorem group_label (t:Fin c.Q) (g:Fin c.r) (i:Fin (members c t g).card):c.vgroup (coordinates c t ⟨g,i⟩) t=g:=
  ((varFiber c t g) ((ordinal _).symm i)).property

def badIDs (lo k:ℕ):=active (excluded c.toSource lo k)
def badFiber (lo k:ℕ):(badIDs c lo k)≃(Packing.BadRows (Fin c.Q) c.r lo k:Type) where
  toFun a:=⟨c.code.symm a.val,by simpa [badIDs,active,excluded,measurementRows] using a.property⟩
  invFun a:=⟨c.code a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    change decide (bad lo k (c.code.symm (c.code a.val)))=true
    rw [Equiv.symm_apply_apply,decide_eq_true_eq];exact (Finset.mem_filter.mp a.property).2⟩⟩
  left_inv a:=Subtype.ext (c.code.apply_symm_apply a.val)
  right_inv a:=Subtype.ext (c.code.symm_apply_apply a.val)
def badOrdinal (lo k:ℕ):Fin (badIDs c lo k).card≃(Packing.BadRows (Fin c.Q) c.r lo k:Type):=
  (ordinal (excluded c.toSource lo k)).symm.trans (badFiber c lo k)
def badLabel (lo k:ℕ) (i:Fin (badIDs c lo k).card):= ((badOrdinal c lo k) i).val

theorem bad_code (lo k:ℕ) (i:Fin (badIDs c lo k).card):c.code (badLabel c lo k i)=select (excluded c.toSource lo k) i:=
  c.code.apply_symm_apply _

def entry (lo k:ℕ) (t:Fin c.Q) (g:Fin c.r) (j:Fin (c.copies*(badIDs c lo k).card)) (v:Fin (members c t g).card):ℤ:=
  let a:=finProdFinEquiv.symm j
  pushRow (c.packing.cells a.1) (character (badLabel c lo k a.2)) (coordinates c t ⟨g,v⟩)

theorem norm (lo k:ℕ) (t:Fin c.Q) (g:Fin c.r) (j:Fin (c.copies*(badIDs c lo k).card)):
    (∑v,|entry c lo k t g j v|)≤(c.Size:ℤ):=by
  have sz:Fintype.card (Walk.L c.toSource)=c.Size:=(Fintype.card_congr c.code).trans (Fintype.card_fin _)
  let a:=finProdFinEquiv.symm j
  rw [←sz]
  exact push_norm (c.packing.cells a.1) (character (badLabel c lo k a.2)) (entry_abs _) (fun v=>coordinates c t ⟨g,v⟩)
    (fun _ _ eq_=>eq_of_heq (Sigma.mk.inj_iff.mp ((coordinates c t).injective eq_)).2)

def subset (n:ℕ) (j:Fin (2^n)):Finset (Fin n):=Finset.univ.filter (fun v=>j.val.testBit v.val=true)
theorem subset_injective (n:ℕ):Function.Injective (subset n):=by
  intro i j same;apply Fin.ext;apply Nat.eq_of_testBit_eq;intro k
  by_cases low:k<n
  · have eq_:=congrArg (fun F:Finset (Fin n)=>decide ((⟨k,low⟩:Fin n)∈F)) same
    simpa [subset] using eq_
  · have high:2^n≤2^k:=Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt low)
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le high),Nat.testBit_lt_two_pow (j.isLt.trans_le high)]
def enumeration (n:ℕ):Enumeration (Finset (Fin n)) where
  rows:=(List.finRange (2^n)).map (subset n)
  nodup:=(List.nodup_finRange _).map (subset_injective n)
  complete A:=by
    have bij:= (Fintype.bijective_iff_injective_and_card (subset n)).mpr ⟨subset_injective n,by simp⟩
    obtain ⟨i,hit⟩:=bij.surjective A;exact List.mem_map.mpr ⟨i,List.mem_finRange _,hit⟩

def layout (lo k:ℕ) (t:Fin c.Q):Layout (Fin c.V) (Fin c.F) where
  ng:=c.r
  size:=fun g=>(members c t g).card
  coords:=coordinates c t
  owner:=fun f=>c.fgroup f t
  count:=fun _=>c.copies*(badIDs c lo k).card
  C:=entry c lo k t
  D:=c.Size
  norm:=norm c lo k t
  order:=fun g=>enumeration (members c t g).card

theorem dimensions (lo k:ℕ) (t:Fin c.Q):
    (∑g,(layout c lo k t).count g)=c.r*(c.copies*binomialTail c.Q c.r lo k) ∧
    (∀g,c.r*(layout c lo k t).size g≤2*c.V) ∧ (layout c lo k t).D=(c.r*c.r)^c.Q:=by
  have rows_: (badIDs c lo k).card=binomialTail c.Q c.r lo k:=by
    have eq_:=Fintype.card_congr (badFiber c lo k)
    simpa only [Fintype.card_coe,Packing.BadRows,measurement_count,Fintype.card_fin] using eq_
  refine ⟨by simp [layout,rows_],?_,?_⟩
  · intro g;have e:=Fintype.card_congr (varFiber c t g);rw [Fintype.card_coe] at e
    change c.r*(members c t g).card≤_;rw [e];exact c.facts.2.2 t g
  · change c.words*c.words=(c.r*c.r)^c.Q;rw [mul_pow];rfl

def rows (lo k:ℕ) (points:Fin c.Q→ℚ) (i:Σf,Occ c f):Fin c.V→ℚ[X]:=
  c.packing.physicalRow (alternator lo k) points i.2.val

theorem valid (lo k:ℕ) (points:Fin c.Q→ℚ) (nz:∀t,points t≠0) (t:Fin c.Q):
    ValidKernel (layout c lo k t) (rows c lo k points) (points t):=by
  intro i g foreign ξ vanishes
  let loc (a:Fin (members c t g).card):=coordinates c t ⟨g,a⟩
  let d:=(c.packing.place i.2.val).1;let cell:=c.packing.cells d;let x:=fillBlock cell loc ξ
  have measured (b:Walk.L c.toSource) (hb:b∈measurementRows lo k):∑y,(character b y:ℤ)*x y=0:=by
    let b':(Packing.BadRows (Fin c.Q) c.r lo k:Type):=⟨b,hb⟩
    let a:Fin c.copies×Fin (badIDs c lo k).card:=(d,(badOrdinal c lo k).symm b')
    have hh:=vanishes (finProdFinEquiv a)
    change (∑v,(entry c lo k t g (finProdFinEquiv a) v:ℚ)*ξ v)=0 at hh
    simp only [entry,Equiv.symm_apply_apply,a,badLabel,Equiv.apply_symm_apply,b',push_cast] at hh
    rw [←push_pair cell (fun y=>((character b y:ℤ):ℚ)) loc ξ];exact hh
  have supp (u:Walk.L c.toSource) (hu:(u t).1≠g):x u=0:=by
    apply Finset.sum_eq_zero;intro a _;apply if_neg;intro hit
    exact hu ((c.packing.coherent d u (loc a) hit t).trans (group_label c t g a))
  change (∑a,(c.packing.physicalRow _ _ i.2.val (loc a)).eval (points t)*ξ a)=0
  rw [Packing.physical_pair]
  apply row_foreign (alternator lo k) points nz (c.packing.place i.2.val).2 t g _ x supp (measurement_kernel lo k x measured)
  rw [c.packing.owns];change g≠c.fgroup (c.fac i.2.val) t;rw [i.2.property];exact foreign

theorem reconstruct {R:Type} [CommRing R] [Algebra ℚ R] (lo k q:ℕ) (points:Fin c.Q→ℚ)
    (distinct:Function.Injective points) (nz:∀t,points t≠0) (φ:(f:Fin c.F)→MvPolynomial (Occ c f) R) (w:Fin c.V→Bool→R)
    (room:(whole φ).totalDegree*k<c.Q*(q+1)):
    (∑A,mark w A*MvPolynomial.eval (fun i=>MainDifferences.point A (c.var i.2.val)) (whole φ))=
      ∑t,∑j:Fin (q+1),algebraMap ℚ R (MainHermite.weight points distinct (q+1) t j)*MainReconstruction.readJet (q+1) j
        (MainReconstruction.node (layout c lo k t) q (rows c lo k points) (points t) φ w):=by
  have restore (i:Σf,Occ c f) (v:Fin c.V):(rows c lo k points i v).eval 0=if v=c.var i.2.val then 1 else 0:=
    c.packing.physical_restore (alternator lo k) points i.2.val v
  have degree_ (i:Σf,Occ c f) (v:Fin c.V):(rows c lo k points i v).natDegree≤k:=
    (c.packing.physical_degree (alternator lo k) points i.2.val v).trans (alternator_degree lo k)
  exact MainReconstruction.exact (V:=Fin c.V) (F:=Fin c.F) (I:=Occ c) points distinct (layout c lo k) q k (rows c lo k points)
    (fun i=>c.var i.2.val) restore degree_ (valid c lo k points nz) φ w (by simpa only [Fintype.card_fin] using room)
end Paper7.MainUniform.ScanLayout
#print axioms Paper7.MainUniform.ScanLayout.dimensions
#print axioms Paper7.MainUniform.ScanLayout.valid
#print axioms Paper7.MainUniform.ScanLayout.reconstruct
