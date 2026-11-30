import Paper7.MainUniformHermiteParameters

/-! The original MAIN nodes are 1,...,Q. Its two signed coefficient
words, their nonzero denominator and their exact rational value arise
from the same ordinary execution on Q,J,i,j. -/
noncomputable section
namespace Paper7.MainUniform.Hermite
open NativeDfsControl NativeDfsControl.Files NativeBinary HermiteEmitter NativeHermiteMachine
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def target (q:Query):Input:=Coefficients.source q.Q q.J q.Q node (mult q) q.i.val q.j.val
def image_ (q:Query):Files.Word:=words (width q) q.Q q.J node (mult q)

theorem prepared:Computes header (fun q=>Fields.bits (target q)):=by
  let mid:=fun q=>pair (header q) (image_ q)
  have begin:Computes header mid:=(copy header).computes.both bank
  have p:Prints mid header:=(copy mid).first
  have data_:Prints mid image_:=(copy mid).second
  exact begin.then_ (frame mid (by decide:6≤252) dims image_ (fun j=>p.then_ (fields j)) data_).computes

theorem injective_nodes (n:ℕ):Function.Injective (atFin n node):=by
  intro i j eq_;apply Fin.ext
  change ((i.val+1:ℕ):ℤ)=((j.val+1:ℕ):ℤ) at eq_
  omega

theorem bit_height (n t:ℕ) (lt_:t<n):|node t|≤(2:ℤ)^n:=by
  rw [node,abs_of_nonneg (by positivity)]
  exact_mod_cast (Nat.succ_le_of_lt lt_).trans (Nat.le_of_lt Nat.lt_two_pow_self)

theorem computed:Computes header answer:=by
  obtain ⟨D,o,F,A,e,clock,form⟩:=Coefficients.ordinary
  let raw:=fun q=>Fields.bits (target q)
  have input:Prints raw (fun q=>Fields.bits (target q)):=copy raw
  have last_:Prints raw answer:=by
    apply input.raw clock;intro q
    exact (form q.Q q.J q.Q node (mult q) q.i q.j (fun _ _=>le_rfl) (bit_height q.Q) (injective_nodes q.Q)).1
  exact prepared.then_ last_.computes

theorem rational (q:Query):
    let n:=Coefficients.readSigned (width q) ((answer q).take (width q))
    let d:=Coefficients.readSigned (width q) ((answer q).drop (width q))
    n=(denPair q).1 ∧ d=(denPair q).2 ∧ d≠0 ∧
    MainHermite.weight (MainSparse.point q.Q) (MainSparse.point_inj q.Q) q.J q.i q.j=(n:ℚ)/d:=by
  obtain ⟨D,o,F,A,e,_,form⟩:=Coefficients.ordinary
  obtain ⟨exact_,nu,de,nz,_⟩:=form q.Q q.J q.Q node (mult q) q.i q.j (fun _ _=>le_rfl) (bit_height q.Q) (injective_nodes q.Q)
  change Fields.bits (F (target q))=answer q at exact_
  change Coefficients.readSigned (width q) ((Fields.bits (F (target q))).take (width q))=(denPair q).1 at nu
  change Coefficients.readSigned (width q) ((Fields.bits (F (target q))).drop (width q))=(denPair q).2 at de
  change Coefficients.readSigned (width q) ((Fields.bits (F (target q))).drop (width q))≠0 at nz
  rw [exact_] at nu de nz
  refine ⟨nu,de,nz,?_⟩
  dsimp only;rw [nu,de,denPair,HermiteEmitter.emit_pair]
  have nodes:HermiteInteger.nodes (atFin q.Q node)=MainSparse.point q.Q:=by
    funext i;simp only [HermiteInteger.nodes,atFin,node,MainSparse.point,Int.cast_natCast]
  have main:=HermiteInteger.main_weight (atFin q.Q node) (injective_nodes q.Q) q.J q.i q.j
  have congr_ (f g:Fin q.Q→ℚ) (hf:Function.Injective f) (hg:Function.Injective g) (same:f=g):
      MainHermite.weight f hf q.J q.i q.j=MainHermite.weight g hg q.J q.i q.j:=by
    subst g;rfl
  exact (congr_ _ _ _ _ nodes).symm.trans main

theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀q:Query,
    let P:=A*((header q).length+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word (header q)) (Fields.word (answer q)) t P ∧
      let n:=Coefficients.readSigned (width q) ((answer q).take (width q))
      let d:=Coefficients.readSigned (width q) ((answer q).drop (width q))
      d≠0 ∧ MainHermite.weight (MainSparse.point q.Q) (MainSparse.point_inj q.Q) q.J q.i q.j=(n:ℚ)/d:=by
  obtain ⟨D,o,A,e,ok⟩:=computed
  refine ⟨D,o,A,e,?_⟩;intro q
  obtain ⟨t,ht,end_⟩:=ok q
  exact ⟨t,ht,end_,(rational q).2.2⟩

end Paper7.MainUniform.Hermite
#print axioms Paper7.MainUniform.Hermite.computed
#print axioms Paper7.MainUniform.Hermite.original
