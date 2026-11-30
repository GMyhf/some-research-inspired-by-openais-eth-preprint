import Paper7.DegreeThreeRegularFile
import Paper7.DegreeThreeRegularConnectors
import Paper7.DegreeThreeRegularNumbering

noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular.Matrix
open PlaneDrawing PlaneDrawing.Numeric PlaneDrawing.RegularPlacement PlaneCross
open scoped Classical
variable (p:Inp) (P:Located p.T)
abbrev W:=(Occurrence.crossed p.T).net
def number:((W p).V⊕Fin 1)≃Fin ((old p).n+1):=((Numeric.crossed p.T).vertices.sumCongr (Equiv.refl _)).trans finSumFinEquiv
theorem inherited (u v:(W p).V):
    (old p).edge ((Numeric.crossed p.T).vertices u) ((Numeric.crossed p.T).vertices v)=true↔(W p).G.adjacent u v:=by
  let r:=(Numeric.crossed p.T).relabel (positive p.T)
  unfold old
  rw [(Numeric.result p.T).matrix_relation]
  constructor
  · rintro ⟨e,hs,hd⟩;obtain ⟨b,rfl⟩:=r.edge.surjective e
    exact ⟨b,r.vertex.injective ((r.source b).symm.trans hs),r.vertex.injective ((r.target b).symm.trans hd)⟩
  · rintro ⟨e,hs,hd⟩;exact ⟨r.edge e,(r.source e).trans (congrArg r.vertex hs),(r.target e).trans (congrArg r.vertex hd)⟩
theorem named (v:(W p).V) (j:Fin 3):((Numeric.crossed p.T).vertices v).val=name p j↔v=pins P j:=by
  change (Numeric.crossed p.T).view.v v=p.n*2+(p.m*12+j.val)↔_
  rw [←pin_id P j,(Numeric.crossed p.T).view.v_inj.eq_iff]
def model:Numbering (Fan.graph (W p).G (pins P)) (output p) where
  num:=number p
  cells:=by
    rintro (u|i) (v|j)
    · change (output p).edge ((Numeric.crossed p.T).vertices u).castSucc ((Numeric.crossed p.T).vertices v).castSucc=true↔_
      rw [old_old,Fan.old_old];exact inherited p u v
    · have e:j=0:=Subsingleton.elim _ _;subst j
      change (output p).edge ((Numeric.crossed p.T).vertices u).castSucc (Fin.last (old p).n)=true↔_
      rw [old_last,Fan.old_apex,decide_eq_true_eq];exact named p P u 1
    · have e:i=0:=Subsingleton.elim _ _;subst i
      change (output p).edge (Fin.last (old p).n) ((Numeric.crossed p.T).vertices v).castSucc=true↔_
      rw [last_old,Fan.apex_old,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
      exact or_congr (named p P v 0) (named p P v 2)
    · have a:i=0:=Subsingleton.elim _ _;have b:j=0:=Subsingleton.elim _ _;subst i;subst j
      change (output p).edge (Fin.last (old p).n) (Fin.last (old p).n)=true↔_
      rw [last_last];exact iff_of_false (by decide) (Fan.no_apex (chain P))
end Paper7.DegreeThreeHamiltonian.Regular.Matrix
namespace Paper7.DegreeThreeHamiltonian.Regular.Fan
variable {V E:Type} (G:Graph V E) (c:Fin 3↪V)
theorem simple (old:Function.Injective (fun e=>(G.src e,G.dst e))):
    Function.Injective (fun e=>((graph G c).src e,(graph G c).dst e)):=by
  rintro (e|j) (f|k) eq
  · exact congrArg Sum.inl (old (Prod.ext (Sum.inl.inj (congrArg Prod.fst eq)) (Sum.inl.inj (congrArg Prod.snd eq))))
  · have s:=congrArg Prod.fst eq;have d:=congrArg Prod.snd eq
    fin_cases k;cases s;cases d;cases s
  · have s:=congrArg Prod.fst eq;have d:=congrArg Prod.snd eq
    fin_cases j;cases s;cases d;cases s
  · have source:=congrArg Prod.fst eq;have target:=congrArg Prod.snd eq
    by_cases a:j=1 <;>by_cases b:k=1
    · exact congrArg Sum.inr (a.trans b.symm)
    · simp [graph,a,b] at source
    · simp [graph,a,b] at source
    · have ends:c j=c k:=by simpa [graph,a,b] using target
      exact congrArg Sum.inr (c.injective ends)
end Paper7.DegreeThreeHamiltonian.Regular.Fan
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Matrix.model
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Fan.simple
