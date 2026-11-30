import Paper7.AlgebraPermissionSparseScalar
import Paper7.FinitePrecisionControlledProgram

/-! Within each ordinary block, refining by the c low digits of the true
normalized scalar freezes every guarded low-word operation at once.
Previously obtained polynomial representatives survive on each new leaf. -/
namespace Paper7.SparseTag
open Finset Polynomial SparseAtlas FinitePrecision PromisePrecision
open TruncatedProbeMenu (Base reduce)
variable {S:Type} [Fintype S] (A:Atlas Base S) (c:ℕ)

noncomputable def label (s:S):A.Cells×Word c:=(A.loc s,reduce c (A.param s))
noncomputable def attained:Finset (A.Cells×Word c):=univ.image (label A c)
noncomputable def tag:Atlas Base S where
  Cells:=(attained A c:Type)
  finite:=inferInstance
  dec:=inferInstance
  loc s:=⟨_,mem_image_of_mem _ (mem_univ s)⟩
  onto:=by rintro ⟨v,hv⟩;obtain ⟨s,_,h⟩:=mem_image.mp hv;exact ⟨s,Subtype.ext h⟩
  param:=A.param

def Stable:Prop:=∀s t,A.loc s=A.loc t→ reduce c (A.param s)=reduce c (A.param t)

theorem stable:Stable (tag A c) c:=fun _ _ h=>congrArg (fun v=>(v.val.2)) h

theorem count:Fintype.card (tag A c).Cells≤Fintype.card A.Cells*2^c:=by
  change Fintype.card (attained A c:Type)≤_
  rw [Fintype.card_coe]
  simpa only [Fintype.card_prod,ZMod.card] using (attained A c).card_le_univ

def Model (G:S→Prop) {w:ℕ} (f:S→Word w):Prop:=
  ∀i:A.Cells,∃P:Base[X],∀s,G s→A.loc s=i→ reduce w (P.eval (A.param s))=f s

variable {A c} {G:S→Prop}
theorem tagged {w:ℕ} {f:S→Word w} (h:Model A G f) (c:ℕ):Model (tag A c) G f:=by
  intro i
  obtain ⟨P,law⟩:=h i.val.1
  exact ⟨P,fun s hs hi=>law s hs (congrArg (fun v=>v.val.1) hi)⟩

omit [Fintype S] in
theorem constant (z:Base) (w:ℕ):Model A G (fun _=>reduce w z):=fun _=>⟨C z,fun _ _ _=>by rw [eval_C]⟩

omit [Fintype S] in
theorem plus {w:ℕ} {f g:S→Word w} (hf:Model A G f) (hg:Model A G g):Model A G (fun s=>f s+g s):=by
  intro i;obtain ⟨P,hP⟩:=hf i;obtain ⟨Q,hQ⟩:=hg i
  exact ⟨P+Q,fun s h hi=>by rw [eval_add,map_add,hP s h hi,hQ s h hi]⟩
omit [Fintype S] in
theorem minus {w:ℕ} {f g:S→Word w} (hf:Model A G f) (hg:Model A G g):Model A G (fun s=>f s-g s):=by
  intro i;obtain ⟨P,hP⟩:=hf i;obtain ⟨Q,hQ⟩:=hg i
  exact ⟨P-Q,fun s h hi=>by rw [eval_sub,map_sub,hP s h hi,hQ s h hi]⟩
omit [Fintype S] in
theorem times {w:ℕ} {f g:S→Word w} (hf:Model A G f) (hg:Model A G g):Model A G (fun s=>f s*g s):=by
  intro i;obtain ⟨P,hP⟩:=hf i;obtain ⟨Q,hQ⟩:=hg i
  exact ⟨P*Q,fun s h hi=>by rw [eval_mul,map_mul,hP s h hi,hQ s h hi]⟩
omit [Fintype S] in
theorem inverse {w:ℕ} {f g:S→Word w} (hf:Model A G f) (leg:∀s,G s→f s*g s=1):Model A G g:=by
  intro i;obtain ⟨P,hP⟩:=hf i
  refine ⟨P^(Fintype.card (Word w)ˣ-1),fun s h hi=>?_⟩
  rw [eval_pow,map_pow,hP s h hi];exact unit_reciprocal_power _ _ (leg s h)

omit [Fintype S] in
theorem agrees {w:ℕ} (P:Base[X]) {x y:Base} (h:reduce w x=reduce w y):
    reduce w (P.eval x)=reduce w (P.eval y):=by
  rw [←eval₂_at_apply,←eval₂_at_apply,eval₂_eq_eval_map,eval₂_eq_eval_map,h]

omit [Fintype S] in
theorem fixed (stable_:Stable A c) {w:ℕ} (small:w≤c) {f:S→Word w} (h:Model A G f) (i:A.Cells):
    ∃b:Word w,∀s,G s→A.loc s=i→f s=b:=by
  obtain ⟨P,hP⟩:=h i;obtain ⟨u,hu⟩:=A.onto i
  refine ⟨reduce w (P.eval (A.param u)),fun s hs hi=>(hP s hs hi).symm.trans (agrees P ?_)⟩
  rw [←reduce_narrow small,←reduce_narrow small];exact congrArg _ (stable_ s u (hi.trans hu.symm))

omit [Fintype S] in
theorem section_ (st:Stable A c) {w h:ℕ} (small:h≤c) {f:S→Word h} (hf:Model A G f):
    Model A G (fun s=>(f s).val: S→Word w):=by
  intro i
  obtain ⟨b,hb⟩:=fixed st small hf i
  exact ⟨C ((b.val:ℕ):Base),fun s hs hi=>by dsimp only;rw [eval_C,map_natCast,hb s hs hi]⟩

omit [Fintype S] in
theorem branch (st:Stable A c) {w h:ℕ} (small:h≤c) {f:S→Word h} (hf:Model A G f)
    (g:Word h→S→Word w) (hg:∀b,Model A (fun s=>G s∧f s=b) (g b)):
    Model A G (fun s=>g (f s) s):=by
  intro i;obtain ⟨b,hb⟩:=fixed st small hf i
  obtain ⟨P,hP⟩:=hg b i
  exact ⟨P,fun s hs hi=>by dsimp only;rw [hb s hs hi];exact hP s ⟨hs,hb s hs hi⟩ hi⟩

#print axioms stable
#print axioms count
#print axioms fixed
#print axioms branch
end Paper7.SparseTag
