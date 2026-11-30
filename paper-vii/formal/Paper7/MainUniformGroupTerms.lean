import Paper7.MainUniformJetRowTerm

/-! Each raw signed incidence belongs to its actual clause. Marker inputs
are selected only for the current owner group, in the original order. -/
noncomputable section
namespace Paper7.MainUniform.GroupTerms
open Postfix JetCompilation JetTerms Scope RowTerm TupleScan ScanLayout MainGroups MainMeasurements Polynomial
open NativeDfsControl NativeDfsControl.Files Numbers
open scoped Polynomial BigOperators

structure Data (c:Scope.Bounded) where
  J : ℕ
  W : ℕ
  sign : Fin c.I→Bool
  marker : Fin c.V→Bool→Arg
  room : Walk.precision c.Q≤W
namespace Data
def ports (d:Data c) (v:Fin c.V):Word:=pair (d.marker v false).file (d.marker v true).file
def file (d:Data c):Word:=pair (pair (tally d.J) (tally d.W)) (pair (List.ofFn d.sign) (Records.serial (List.ofFn d.ports)))
def formula {S:Type} [CommRing S] (d:Data c) (f:Fin c.F):MvPolynomial (Occ c f) S:=
  1-∏j:Occ c f,if d.sign j.val then 1-MvPolynomial.X j else MvPolynomial.X j
def weight {S:Type} [CommRing S] [Algebra ℚ S] (d:Data c) (x:ℕ→S) (v:Fin c.V) (bit:Bool):S:=atomValue d.W x (d.marker v bit)
end Data

structure Work where
  a : TupleScan.Candidate
  d : Data a.q.p.c
  T : Finset (Fin a.q.p.c.V)
  interval : a.q.p.lo+a.q.p.k≤a.q.p.c.Q
namespace Work
abbrev c (p:Work):=p.a.q.p.c
def file (p:Work):Word:=pair p.a.source (pair p.d.file (RowArgument.Query.mask p.T))
def rq (p:Work) (i:Fin p.c.I):RowArgument.Query:=⟨p.c,p.a.q.p.lo,p.a.q.p.k,p.a.q.p.t,0,i,p.a.global,p.T,p.interval⟩
def axis (p:Work) (i:Fin p.c.I):Axis:=⟨p.rq i,p.d.J,p.d.W,p.d.room⟩
def unit (p:Work):Term p.d.J:=scalar _ p.d.W 1
def zero (p:Work):Term p.d.J:=scalar _ p.d.W 0
def reject (p:Work) (i:Fin p.c.I):Term p.d.J:=if p.d.sign i then complement p.d.W (p.axis i).term_ else (p.axis i).term_
def factor (p:Work) (f:Fin p.c.F):Term p.d.J:=complement p.d.W (Term.folded true p.unit
    (List.ofFn (fun i:Fin p.c.I=>if p.c.fac i=f then p.reject i else p.unit)))
def owned (p:Work) (f:Fin p.c.F):Term p.d.J:=if p.c.fgroup f p.a.q.p.t=p.a.g then p.factor f else p.unit
def marker (p:Work) (v:Fin p.c.V):Term p.d.J:=if p.c.vgroup v p.a.q.p.t=p.a.g then
  embed p.d.J p.d.W (p.d.marker v (decide (v∈p.a.global))) else p.unit
def group (p:Work):Term p.d.J:=.binary true (Term.folded true p.unit (List.ofFn p.marker)) (Term.folded true p.unit (List.ofFn p.owned))
def term_ (p:Work):Term p.d.J:=if p.a.used then p.group else p.zero

theorem width (p:Work):2≤p.d.W:=(Nat.le_add_left 2 _).trans p.d.room
theorem one_eval {S:Type} [CommRing S] [Algebra ℚ S] (p:Work) (x:ℕ→S):Same p.d.J (meaning p.d.W x p.unit) 1:=by
  simpa only [Int.cast_one,map_one] using scalar_eval (J:=p.d.J) p.d.W 1 x p.width (by decide)
theorem zero_eval {S:Type} [CommRing S] [Algebra ℚ S] (p:Work) (x:ℕ→S):Same p.d.J (meaning p.d.W x p.zero) 0:=by
  simpa only [Int.cast_zero,map_zero] using scalar_eval (J:=p.d.J) p.d.W 0 x p.width (by decide)

def val {S:Type} [CommRing S] [Algebra ℚ S] (p:Work) (i:Fin p.c.I):S[X]:=(p.rq i).target.map (algebraMap ℚ S)
def bad {S:Type} [CommRing S] [Algebra ℚ S] (p:Work) (i:Fin p.c.I):S[X]:=if p.d.sign i then 1-p.val i else p.val i
theorem rejected {S:Type} [CommRing S] [Algebra ℚ S] (p:Work) (x:ℕ→S) (i:Fin p.c.I):
    Same p.d.J (meaning p.d.W x (p.reject i)) (p.bad i):=by
  have ha:= (p.axis i).exact x
  by_cases hit:p.d.sign i
  · rw [reject,if_pos hit,bad,if_pos hit];exact complement_eval _ _ _ _ p.width ha
  · rw [reject,if_neg hit,bad,if_neg hit];exact ha

theorem argument {S:Type} [CommRing S] [Algebra ℚ S] (p:Work) (f:Fin p.c.F) (i:Occ p.c f):
    p.val i.val=MainGroups.argument (R:=S) (ScanLayout.rows p.c p.a.q.p.lo p.a.q.p.k MainLayout.node)
      (MainLayout.node p.a.q.p.t) p.a.global p.T ⟨f,i⟩:=by
  let z:=algebraMap ℚ S
  let q:=p.rq i.val;let t:ℚ:=MainLayout.node p.a.q.p.t
  have shift (a:ℚ[X]):(taylor t a).divX.map z=(taylor (z t) (a.map z)).divX:=by
    ext k;simp only [coeff_map,coeff_divX];exact MainHermite.map_taylor_coeff z t a _
  rw [MainGroups.argument,MainJets.evaluate_argument]
  unfold val RowArgument.Query.target
  simp only [Nat.cast_add,Nat.cast_one]
  change ((∑v∈p.a.global,C ((q.entry v).rowPolynomial.eval t))+∑v∈p.T,(taylor t (q.entry v).rowPolynomial).divX*X).map z=
    C (∑v∈p.a.global,(((q.entry v).rowPolynomial.map z).eval (z t)))+∑v∈p.T,(taylor (z t) ((q.entry v).rowPolynomial.map z)).divX*X
  simp only [Polynomial.map_add,Polynomial.map_sum,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,shift,map_sum]
  congr 1;apply Finset.sum_congr rfl;intro v _;rw [eval_map,eval₂_hom]

theorem fiber {I R:Type} [Fintype I] [CommMonoid R] (P:I→Prop) [DecidablePred P] (f:I→R):
    (∏i,if P i then f i else 1)=∏j:Subtype P,f j.val:=by
  rw [←Finset.prod_filter];exact Finset.prod_subtype _ (by simp) f

theorem factor_eval {S:Type} [CommRing S] [Algebra ℚ S] (p:Work) (x:ℕ→S) (f:Fin p.c.F):
    Same p.d.J (meaning p.d.W x (p.factor f)) (MvPolynomial.eval₂Hom C (fun i:Occ p.c f=>p.val i.val) (p.d.formula f)):=by
  let ts:=fun i:Fin p.c.I=>if p.c.fac i=f then p.reject i else p.unit
  let vs:=fun i:Fin p.c.I=>if p.c.fac i=f then p.bad (S:=S) i else 1
  have items (i:Fin p.c.I):Same p.d.J (meaning p.d.W x (ts i)) (vs i):=by
    unfold ts vs;split
    · exact p.rejected x i
    · exact p.one_eval x
  have h:=complement_eval _ _ _ _ p.width (folded_product p.d.W x p.unit ts vs (p.one_eval x) items)
  change Same _ _ (MvPolynomial.eval₂Hom C _ _) 
  convert h using 1
  simp only [Data.formula,map_sub,map_one,map_prod,vs,fiber]
  congr 1;apply Finset.prod_congr rfl;intro j _
  unfold bad;split <;>simp_all

theorem primary_product {S:Type} [CommRing S] [Algebra ℚ S] (p:Work) (x:ℕ→S):
    (∏v:Fin p.c.V,if p.c.vgroup v p.a.q.p.t=p.a.g then C (p.d.weight x v (decide (v∈p.a.global))) else 1)=
      C (∏v:Fin (members p.c p.a.q.p.t p.a.g).card,p.d.weight x (coordinates p.c p.a.q.p.t ⟨p.a.g,v⟩) (decide (v∈p.a.assignment p.a.g))):=by
  rw [fiber,map_prod]
  let t:=p.a.q.p.t;let g:=p.a.g
  let e:=((FilterRank.ordinal (MeasurementFiles.block p.c.toSource t g)).symm.trans (varFiber p.c t g))
  let val_:=fun v:{v:Fin p.c.V//p.c.vgroup v t=g}=>C (p.d.weight x v.val (decide (v.val∈p.a.global)))
  calc
    _=∏j:Fin (members p.c t g).card,val_ (e j):=(e.prod_comp val_).symm
    _=_:=by
      apply Finset.prod_congr rfl;intro j _
      have hit:coordinates p.c t ⟨g,j⟩∈p.a.global ↔ j∈p.a.assignment g:=join_own .. 
      change C (p.d.weight x (coordinates p.c t ⟨g,j⟩) (decide (coordinates p.c t ⟨g,j⟩∈p.a.global)))=_
      simp only [hit];rfl
end Work
end Paper7.MainUniform.GroupTerms
#print axioms Paper7.MainUniform.GroupTerms.Work.factor_eval
#print axioms Paper7.MainUniform.GroupTerms.Work.primary_product
