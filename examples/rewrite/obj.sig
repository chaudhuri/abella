sig obj.

kind tm   type.
type app  tm -> tm -> tm.
type abs  (tm -> tm) -> tm.

type val  tm -> o.
type eq   tm -> tm -> o.
