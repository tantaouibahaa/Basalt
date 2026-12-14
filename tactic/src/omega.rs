//! stub
use crate::tacm::{TacM, err};
use elab::EResult;
use kernel::expr::MVarId;
impl<'e, 'a> TacM<'e, 'a> {
    pub fn omega(&mut self, _g: MVarId) -> EResult<()> {
        err(self.span, "omega: not yet")
    }
}
