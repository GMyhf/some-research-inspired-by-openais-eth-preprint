import Paper7.MainExactParityMachine
import Paper7.MainLiteralMarks

/-! Run the graph on the free literal parameters of precisely the marked set.
Its coefficients are the completion counts for the original sparse branch. -/
namespace Paper7.MainExactParity.Machine
open MainGroups MainReconstruction MvPolynomial
open scoped BigOperators Polynomial Classical
variable {V F:Type} {I:F→Type} [Fintype V] [DecidableEq V] [Fintype F] [∀f,Fintype (I f)] [∀f,DecidableEq (I f)]

noncomputable def pin (M:Finset V) (u:V×Bool):MvPolynomial (↥M×Bool) ℚ:=
  if h:u.1∈M then X (⟨u.1,h⟩,u.2) else 1

omit [Fintype F] in
theorem marked_pattern (M U:Finset V):
    mark (MainMarkedReuse.weight (R:=MvPolynomial (↥M×Bool) ℚ) M (fun v b=>pin M (v,b))) U=
      ∏v:↥M,X (v,decide (v.val∈U)):=by
  let lit (v:V):=pin M (v,decide (v∈U))
  have univ_:(∏v,if v∈M then lit v else 1)=∏v∈M,lit v:=by
    rw [Finset.prod_ite];simp
  simp only [mark,MainMarkedReuse.weight,Algebra.algebraMap_self_apply]
  rw [univ_,←Finset.prod_coe_sort M lit]
  apply Finset.prod_congr rfl;intro v _
  simp only [lit,pin,v.property,dif_pos,Subtype.coe_eta]

theorem polynomial (terms:∀f,List (Finset (I f))) (k:F→ℕ) (width:∀f T,T∈terms f→T.card≤k f)
    (b Q:ℕ) (hQ:0<Q) (p:Fin Q→ℚ) (inj:Function.Injective p) (L:Fin Q→Layout V F) (M:Finset V)
    (row:(Σ f,I f)→V→ℚ[X]) (coord:(Σf,I f)→V) (restore:∀i v,(row i v).eval 0=if v=coord i then 1 else 0)
    (bound:∀i v,(row i v).natDegree≤b) (kernel:∀t,ValidKernel (L t) row (p t)):
    (make terms k b Q p inj L M row).evalMap (algebraMap ℚ _) (pin M) ()=
      MainMarks.formal (fun (U:Finset V) (v:↥M)=>decide (v.val∈U))
        (fun U=>if consistent terms coord U then (1:ℚ) else 0):=by
  rw [original terms k width b Q hQ p inj L M row coord restore bound kernel,MainMarks.marker_identity]
  apply Finset.sum_congr rfl;intro U _
  split <;> simp [*,marked_pattern]

theorem exact_coefficients (terms:∀f,List (Finset (I f))) (k:F→ℕ) (width:∀f T,T∈terms f→T.card≤k f)
    (b Q:ℕ) (hQ:0<Q) (p:Fin Q→ℚ) (inj:Function.Injective p) (L:Fin Q→Layout V F) (M:Finset V)
    (row:(Σ f,I f)→V→ℚ[X]) (coord:(Σf,I f)→V) (restore:∀i v,(row i v).eval 0=if v=coord i then 1 else 0)
    (bound:∀i v,(row i v).natDegree≤b) (kernel:∀t,ValidKernel (L t) row (p t)) (u:↥M→Bool):
    coeff (MainMarks.exponent u) ((make terms k b Q p inj L M row).evalMap (algebraMap ℚ _) (pin M) ())=
      (Finset.univ.filter (fun U:Finset V=>(fun v:↥M=>decide (v.val∈U))=u ∧ consistent terms coord U)).card:=by
  rw [polynomial terms k width b Q hQ p inj L M row coord restore bound kernel,MainMarks.named_coeff]
  simp only [Finset.sum_boole,Finset.filter_filter]

end Paper7.MainExactParity.Machine
#print axioms Paper7.MainExactParity.Machine.exact_coefficients
