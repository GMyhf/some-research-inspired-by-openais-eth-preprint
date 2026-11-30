import Paper7.AlgebraPermissionGaussianSchurTable
import Paper7.AlgebraPermissionGaussianSwapCells

/-! Prefix preservation also holds on singular and inactive paths.
It follows from physical destinations, irrespective of the arithmetic
contents or of a zero dummy divisor. -/
namespace Paper7.PermissionGaussianPreserve
open NativeBinary WordSimulation.MultiTape Interpreter Flat

def Keeps (d:ℕ) (xs:List Row):Prop:=∀m:ℤ→Bool,∀i:ℕ,i<d → rows 0 m xs i=m i

theorem smaller {d e:ℕ} {xs:List Row} (save:Keeps e xs) (h:d≤e):Keeps d xs:=
  fun m i hi=>save m i (hi.trans_le h)
theorem append {xs ys:List Row} (h:Keeps d xs) (j:Keeps d ys):Keeps d (xs++ys):=by
  intro m i hi;rw [rows_append,j _ i hi,h _ i hi]
theorem loop {ι:Type} (ls:List ι) (f:ι→List Row) (h:∀i∈ls,Keeps d (f i)):Keeps d (ls.flatMap f):=by
  induction ls with
  | nil=>intro m i _;rfl
  | cons u us ih=>
    rw [List.flatMap_cons];exact append (h u (List.mem_cons_self ..)) (ih (fun v hv=>h v (List.mem_cons_of_mem _ hv)))

theorem divide (w a b d:ℕ) (hb:b+w≤d):Keeps d (PermissionDivisionSweep.rows_ w a b d):=by
  intro m i hi;rw [PermissionDivisionSweep.rows_,rows_append]
  exact (PermissionDivisionSweep.old w b d w a _ hb i hi).trans ((PermissionDivisionSweep.initialized w d m).1 i hi)

theorem core (w a b sa sb d:ℕ) (hb:b+w≤d):Keeps d (PermissionGaussianDivideCore.code_ w a b sa sb d):=by
  have ge:d≤PermissionGaussianDivideCore.flag w d:=(PermissionDivisionSweep.bounds w d (w+1)).2.2
  intro m i hi
  simp only [PermissionGaussianDivideCore.code_,rows_append,rows]
  rw [PermissionGaussianNegate.before _ _ _ _ _ i (by omega)]
  simp only [gate_value,if_neg (by omega:(i:ℤ)≠(PermissionGaussianDivideCore.flag w d:ℤ))]
  exact divide w a b d hb m i hi

theorem abs_end (w d:ℕ):d≤PermissionGaussianNegate.end_ w d:=by
  unfold PermissionGaussianNegate.end_ PermissionGaussianNegate.out PermissionGaussianNegate.mux PermissionGaussianNegate.scratch;omega

theorem wordDivide (k a b d:ℕ):Keeps d (PermissionGaussianWordDivide.code_ k a b d):=by
  let w:=k+1
  let d₂:=PermissionGaussianNegate.end_ w d
  let d₃:=PermissionGaussianNegate.end_ w d₂
  have one:Keeps d (PermissionGaussianNegate.code_ w a (a+k) d):=fun m i hi=>PermissionGaussianNegate.before _ _ _ _ m i hi 
  have two:Keeps d₂ (PermissionGaussianNegate.code_ w b (b+k) d₂):=fun m i hi=>PermissionGaussianNegate.before _ _ _ _ m i hi 
  exact append (append one (smaller two (abs_end w d))) (smaller (core w _ _ _ _ d₃ le_rfl) ((abs_end w d).trans (abs_end w d₂)))

theorem numerator (w a b c e d:ℕ) (ha:a+w≤d) (hb:b+w≤d) (hc:c+w≤d) (he:e+w≤d):
    Keeps d (PermissionGaussianNumerator.code_ w a b c e d):=by
  let d₂:=PermissionGaussianNumerator.next w d
  let d₃:=PermissionGaussianNumerator.subAt w d
  have d₁:d≤d₂:=(PermissionGaussianNumerator.ranges w d).1
  have d₂g:d₂≤d₃:=(PermissionGaussianNumerator.ranges w d₂).1
  have h:Keeps d (mulRows w w a b d (PermissionGaussianNumerator.carry w d)):=fun m i hi=>
    mul_old w w a b d _ m ha hb le_rfl i hi
  have h₂:Keeps d₂ (mulRows w w c e d₂ (PermissionGaussianNumerator.carry w d₂)):=fun m i hi=>
    mul_old w w c e d₂ _ m (hc.trans d₁) (he.trans d₁) le_rfl i hi
  have h₃:Keeps d₃ (subRows w (PermissionGaussianNumerator.pOut w d) (PermissionGaussianNumerator.pOut w d₂) d₃ (d₃+2*w)):=
    fun m i hi=>sub_old w _ _ d₃ _ m ((PermissionGaussianNumerator.ranges w d).2.1.trans d₂g) le_rfl i hi
  exact append (append h (smaller h₂ d₁)) (smaller h₃ (d₁.trans d₂g))

theorem cell (k a b c e previous dst d:ℕ) (ha:a+(k+1)≤d) (hb:b+(k+1)≤d) (hc:c+(k+1)≤d) (he:e+(k+1)≤d) (hd:dst≤d):
    Keeps dst (PermissionGaussianCellExecution.write k a b c e previous dst d):=by
  have l:d≤PermissionGaussianCellExecution.source k d:=by
    have h:=(PermissionGaussianNumerator.ranges (k+1) d).2.2.1
    unfold PermissionGaussianCellExecution.source PermissionGaussianNumerator.end_;omega
  have c₁:=numerator (k+1) a b c e d ha hb hc he
  have c₂:=wordDivide k (PermissionGaussianNumerator.out (k+1) d) previous (PermissionGaussianCellExecution.source k d)
  exact append (smaller (append c₁ (smaller c₂ l)) hd) (fun m i hi=>copy_other _ _ _ _ m (.inl hi))

theorem first (w n:ℕ) (A:ℕ→ℕ) (flags dst tmp:ℕ) (dle:dst≤tmp):
    Keeps dst (PermissionGaussianSwapCells.firstCode w n A flags dst tmp):=by
  apply append
  · exact fun m i hi=>select_old w n A flags tmp m i (hi.trans_le dle)
  · exact fun m i hi=>copy_other _ _ _ _ m (.inl hi)

theorem tail (w a b flag dst tmp:ℕ) (dle:dst≤tmp):
    Keeps dst (PermissionGaussianSwapCells.tailCode w a b flag dst tmp):=by
  apply append
  · exact fun m i hi=>mux_old w a b flag tmp m i (hi.trans_le dle)
  · exact fun m i hi=>copy_other _ _ _ _ m (.inl hi)

#print axioms divide
#print axioms wordDivide
#print axioms cell
end Paper7.PermissionGaussianPreserve
