import ChronologyPhysical

namespace Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open PermissionDiagonalOrder Paper7.DiagonalFrontend

theorem strict_result_bound (z : CertifiedFiberTape.Job) :
    CertifiedFiberTape.result z < z.q.n+total z.q.cnf := by
  unfold CertifiedFiberTape.result
  split
  · rename_i fit
    have hx := z.fit _ (List.getElem_mem fit)
    omega
  · have hx := z.wanted.isLt
    omega

theorem next_bound (a : CloneRequest) : next a < a.q.n+total a.q.cnf := by
  unfold next
  split
  · exact strict_result_bound _
  · exact strict_result_bound _

#print axioms next_bound
end Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical